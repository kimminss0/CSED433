(**************************************************************)
(*
  CSE-433 Logic in Computer Science, POSTECH (gla@postech.ac.kr)
    --- Midterm, Fall 2025

  You may use any tactic/tactical/command and any standard library in Coq.
  For example, the sample solution uses many lemmas as hints for auto/eauto tactics:

    Hint Constructors bvalue nvalue.
    Hint Resolve value_is_normal_form nvalue_is_normal_form.
    Hint Unfold value normal_form.

  You may also introduce any lemma.

  Remark on 'generalize dependent':
  Feel free to use 'generalize dependent' in your proof, but if you would like to avoid
  using 'generalize dependent', you can introduce an auxiliary lemma/theorem.
  For example, suppose that you want to prove 'eval_deterministic'.

Theorem eval_deterministic : forall t t' t'',
  eval t t' ->
  eval t t'' ->
  t' = t''.

  Perhaps you want to apply induction on _eval t t'_, but you also do not want to leave t'' fixed.
  To avoid the use of 'generalize dependent', you could use the following auxiliary lemma:

Theorem eval_deterministic_aux : forall t t',
  eval t t' ->
  forall t'',
    eval t t'' ->
    t' = t''.

  It's up to your proof style whether or not to use 'generalize dependent'.
 *)
(**************************************************************)

(**************************************************************)
(*

Author:             Minseo Kim
Coq Version:        8.20.1

 *)
(**************************************************************)

(**************************************************************)
(** Definition of the simple language over natural numbers and booleans *)
(**************************************************************)


(** terms
*)

Inductive tm : Set :=
| tm_true : tm
| tm_false : tm
| tm_if : tm -> tm -> tm -> tm
| tm_zero : tm
| tm_succ : tm -> tm
| tm_pred : tm -> tm
| tm_iszero : tm -> tm.

(** values
*)

Inductive bvalue : tm -> Prop :=
| b_true : bvalue tm_true
| b_false : bvalue tm_false.

Inductive nvalue : tm -> Prop :=
| n_zero : nvalue tm_zero
| n_succ : forall t,
    nvalue t ->
    nvalue (tm_succ t).

(* Use 'unfold value' to expand 'value' into its definition. *)
Definition value (t : tm) : Prop :=
  bvalue t \/ nvalue t.

(** small-step semantics
*)

Inductive eval : tm -> tm -> Prop :=
| e_iftrue : forall t2 t3,
    eval (tm_if tm_true t2 t3) t2
| e_iffalse : forall t2 t3,
    eval (tm_if tm_false t2 t3) t3
| e_if : forall t1 t1' t2 t3,
    eval t1 t1' ->
    eval (tm_if t1 t2 t3) (tm_if t1' t2 t3)
| e_succ : forall t t',
    eval t t' ->
    eval (tm_succ t) (tm_succ t')
| e_predzero :
    eval (tm_pred tm_zero) tm_zero
| e_predsucc : forall t,
    nvalue t ->
    eval (tm_pred (tm_succ t)) t
| e_pred : forall t t',
    eval t t' ->
    eval (tm_pred t) (tm_pred t')
| e_iszerozero :
    eval (tm_iszero tm_zero) tm_true
| e_iszerosucc : forall t,
    nvalue t ->
    eval (tm_iszero (tm_succ t)) tm_false
| e_iszero : forall t t',
    eval t t' ->
    eval (tm_iszero t) (tm_iszero t').

(** normal form
*)

(* Use 'unfold normal_form' to expand 'normal_form' into its definition. *)
Definition normal_form (t : tm) : Prop :=
  ~ exists t', eval t t'.

(**************************************************************)
(** Deterministic reduction *)
(*
  The goal is to prove eval_deterministic.
  We list some lemmas that are used in the sample solution.
 *)
(**************************************************************)

Hint Constructors bvalue nvalue : core.
Hint Unfold value normal_form : core.

Lemma bvalue_is_normal_form : forall v,
  bvalue v ->
  normal_form v.
Proof.
  intros v H [t H_eval].
  destruct H; inversion H_eval.
Qed.

Lemma nvalue_is_normal_form : forall v,
  nvalue v ->
  normal_form v.
Proof.
  intros v H [t H_eval].
  generalize dependent t.
  induction H; intros; inversion H_eval.
  eauto.
Qed.

Lemma value_is_normal_form : forall v,
  value v ->
  normal_form v.
Proof.
  intros v H.
  destruct H; auto using bvalue_is_normal_form, nvalue_is_normal_form.
Qed.

Lemma value_cannot_eval : forall t t',
  value t -> eval t t' -> False.
Proof.
  intros; eapply value_is_normal_form; eauto.
Qed.

Hint Resolve e_iftrue e_iffalse e_if : core.
Hint Resolve e_succ e_predzero e_predsucc e_pred : core.
Hint Resolve e_iszerozero e_iszerosucc e_iszero : core.
Hint Resolve value_is_normal_form value_cannot_eval : core.

(** Theorem eval_deterministic *)

Theorem eval_deterministic : forall t t' t'',
  eval t t' ->
  eval t t'' ->
  t' = t''.
Proof.
  intros t t' t'' H H'.
  generalize dependent t''.
  induction H; intros t'' H'; inversion H'; subst;
    try solve [ auto ];
    try solve [ exfalso; eauto ];
    solve [ f_equal; auto ].
Qed.


(**************************************************************)
(** Verifying the interpreter *)
(*
  The goal is to prove interp_reduces and interp_fully_reduces.
  We list some lemmas that are used in the sample solution.
 *)
(**************************************************************)

(** multi-step evaluation
*)

Inductive eval_many : tm -> tm -> Prop :=
| m_refl : forall t,
    eval_many t t
| m_step : forall t t' u,
    eval t t' ->
    eval_many t' u ->
    eval_many t u.

Inductive nat_option : Set :=
| some_nat : nat -> nat_option
| no_nat : nat_option.

Fixpoint tm_to_nat (t : tm) {struct t} : nat_option :=
  match t with
  | tm_zero => some_nat O
  | tm_succ t1 =>
      match tm_to_nat t1 with
      | some_nat n => some_nat (S n)
      | no_nat => no_nat
      end
  | _ => no_nat
  end.

(** returns the normal form of its argument according to the small-step
    semantics given by eval.
*)

Fixpoint interp (t:tm) {struct t} : tm :=
match t with
| tm_true => tm_true
| tm_false => tm_false
| tm_if t1 t2 t3 =>
  match interp t1 with
  | tm_true => interp t2
  | tm_false => interp t3
  | t1' => tm_if t1' t2 t3
  end
| tm_zero => tm_zero
| tm_succ t' => tm_succ (interp t')
| tm_pred t' =>
  match interp t' with
  | tm_zero => tm_zero
  | tm_succ t'' =>
    match tm_to_nat t'' with
    | some_nat _ => t''
    | no_nat => tm_pred (tm_succ t'')
    end
  | t'' => tm_pred t''
  end
| tm_iszero t' =>
  match interp t' with
  | tm_zero => tm_true
  | tm_succ t'' =>
    match tm_to_nat t'' with
    | some_nat _ => tm_false
    | no_nat => tm_iszero (tm_succ t'')
    end
  | t'' => tm_iszero t''
  end
end.

(** Lemmas *)

Hint Resolve m_refl : core.

(* These may dramatically increase the search space. *)
Hint Resolve m_step : core.

Lemma m_one : forall t1 t2,
  eval t1 t2 ->
  eval_many t1 t2.
Proof.
  eauto.
Qed.

Lemma m_trans : forall t t' u,
  eval_many t t' ->
  eval_many t' u ->
  eval_many t u.
Proof.
  intros.
  induction H; eauto.
Qed.

Lemma m_if : forall t1 u1 t2 t3,
  eval_many t1 u1 ->
  eval_many (tm_if t1 t2 t3) (tm_if u1 t2 t3).
Proof.
  intros.
  induction H; eauto.
Qed.

Lemma m_pred : forall t u,
  eval_many t u ->
  eval_many (tm_pred t) (tm_pred u).
Proof.
  intros.
  induction H; eauto.
Qed.

Lemma m_succ : forall t u,
  eval_many t u ->
  eval_many (tm_succ t) (tm_succ u).
Proof.
  intros.
  induction H; eauto.
Qed.

Lemma m_iszero : forall t u,
  eval_many t u ->
  eval_many (tm_iszero t) (tm_iszero u).
Proof.
  intros.
  induction H; eauto.
Qed.

Lemma tm_to_nat_dom_only_nvalue : forall v n,
  tm_to_nat v = some_nat n -> nvalue v.
Proof.
  induction v; intros n H; try discriminate; auto.
  simpl in H.
  destruct tm_to_nat; try discriminate; eauto.
Qed.

Hint Resolve m_one m_trans : core.
Hint Resolve tm_to_nat_dom_only_nvalue : core.

(* These may dramatically increase the search space. *)
Hint Resolve m_if m_succ m_pred m_iszero : core.

(** Theorem interp_reduces *)

Theorem interp_reduces : forall t,
  eval_many t (interp t).
Proof.
  induction t; simpl;
    try solve [ auto ];
    repeat match goal with
      | [ |- context [interp ?x] ]    => destruct (interp x)    eqn:?
      | [ |- context [tm_to_nat ?x] ] => destruct (tm_to_nat x) eqn:?
    end;
    eauto 7.
Qed.

(** Lemmas *)

Lemma nvalue_cannot_be_no_nat : forall t,
  nvalue t -> tm_to_nat t = no_nat -> False.
Proof.
  intros t H H0.
  induction H; try discriminate.
  simpl in H0.
  destruct tm_to_nat; try discriminate; auto.
Qed.

Hint Resolve nvalue_cannot_be_no_nat : core.

(** Theorem interp_fully_reduces *)

Theorem interp_fully_reduces : forall t,
  normal_form (interp t).
Proof.
  induction t; simpl;
    try solve [ auto ];
    repeat match goal with
      | [ |- context [interp ?x] ]    => destruct (interp x)    eqn:?
      | [ |- context [tm_to_nat ?x] ] => destruct (tm_to_nat x) eqn:?
    end;
    solve [ intros [x H]; inversion H; subst; eauto ].
Qed.
