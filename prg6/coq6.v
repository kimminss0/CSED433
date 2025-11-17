(*
  CSE-433 Logic in Computer Science, POSTECH (gla@postech.ac.kr)
    --- Inductive Proofs

  The handin directory is programming2.postech.ac.kr:/home/class/cs433/handin/<HemosID>/.
 *)

Section Paren.

Inductive E : Set :=
| LP : E
| RP : E.

Inductive T : Set :=
| eps : T
| cons : E -> T -> T
where "e :: s" := (cons e s).

Fixpoint concat (s1 s2:T) {struct s1} : T :=
match s1 with
| eps => s2
| cons e s2' => cons e (concat s2' s2) end
where "s1 ++ s2" := (concat s1 s2).

(* You may use the following notations if you would like to learn the Notation command of Coq.
 *)
(* for Coq 8.3 *)
(*
Notation " s :: t " := (cons s t) (at level 65, right associativity).
Notation " s ++ t " := (concat s t) (at level 66, left associativity).
 *)
(* for Coq 8.2 *)
(* Notation " s ::: t " := (cons s t) (at level 65, right associativity). *)
(* Notation " s +++ t " := (concat s t) (at level 66, left associativity). *)
Notation LPs := (cons LP eps).
Notation RPs := (cons RP eps).

Inductive mparen : T -> Prop :=
| m_eps : mparen eps
| m_par : forall (s:T), mparen s -> mparen (LPs ++ s ++ RPs)
| m_seq : forall (s1 s2:T), mparen s1 -> mparen s2 -> mparen (s1 ++ s2).

Inductive lparen : T -> Prop :=
| l_eps : lparen eps
| l_seq : forall (s1 s2:T), lparen s1 -> lparen s2 -> lparen (LPs ++ s1 ++ RPs ++ s2).

Inductive tparen : T -> Prop :=
| t_eps : tparen eps
| t_seq : forall (s1 s2:T), tparen s1 -> tparen s2 -> tparen (s1 ++ LPs ++ s2 ++ RPs).

(*
Suppose that you want to prove the following lemma:

  Lemma tparenConcat : forall (s s':T), tparen s -> tparen s' -> tparen (concat s s').

You will find that in order to prove this lemma, you want to apply induction on
tparen s', not on tparen s.  So, you may try the following sequence of tactics:

  Lemma tparenConcat : forall (s s':T), tparen s -> tparen s' -> tparen (concat s s').
  Proof.
  intros s s' H H'.
  induction H'.

Unfortunately when you apply induction on H', s becomes fixed because the
hypothesis of tparen s appears before the hypothesis tparen s'.  What you want
is to apply induction on H' while s remains a variable ranging over datatype T.
In other words, what you realy want to do is to prove the following lemma

  Lemma tparenConcat' : forall (s':T), tparen s' -> forall (s:T), tparen s -> tparen (concat s s').

by applying induction on tparen s':

  Lemma tparenConcat' : forall (s':T), tparen s' -> forall (s:T), tparen s -> tparen (concat s s').
  Proof.
  intros s' H'.
  induction H'.

Note that both tparenConcat and tparenConcat' state the same logical formula.

Then how can we complete the proof of tparenConcat?

The common solution is to use the 'generalize dependent' tactic.  Executing
'generalize dependent x' moves term x as well as all its related hypotheses
back to the goal.  See the example below to see how it works:

  Lemma tparenConcat : forall (s s':T), tparen s -> tparen s' -> tparen (concat s s').
  Proof.
  intros s s' H H'.
  generalize dependent s.
  generalize dependent s'.

The goal has changed to tparenConcat' and you can apply induction on s' now.

The second solution is not to use the 'generalize dependent' tactic at all but
instead to rewrite the goal. For example, instead of proving tparenConcat, you
could prove tparenConcat' instead, which is no harder to prove than
tparenConcat.  If you find yourself trying the 'generalize dependent' tactic,
you could rewrite rewriting the theorem and dispense with the use of the
'generalize dependent' tactic.
*)

Lemma eps_left : forall s:T, eps ++ s = s.
Proof.
auto.
Qed.

Lemma eps_right : forall s:T, s ++ eps = s.
Proof.
intro s.
induction s.
- auto.
- simpl.
  rewrite IHs.
  auto.
Qed.

Lemma concat_assoc : forall (s1 s2 s3:T), s1 ++ s2 ++ s3 = (s1 ++ s2) ++ s3.
Proof.
intro s1.
induction s1.
- auto.
- intros s2 s3.
  rewrite <- (eps_left s1).
  simpl.
  rewrite (IHs1 s2 s3).
  auto.
Qed.

Lemma lparen_concat : forall (s1 s2:T), lparen s1 -> lparen s2 -> lparen (s1 ++ s2).
Proof.
intros s1 s2 H1 H2.
generalize dependent s2.
induction H1.
- intros.
  rewrite eps_left.
  auto.
- intros.
  rewrite <- concat_assoc.
  rewrite <- concat_assoc.
  rewrite <- concat_assoc.
  auto using l_seq.
Qed.

Lemma tparen_concat : forall (s1 s2:T), tparen s1 -> tparen s2 -> tparen (s1 ++ s2).
Proof.
intros s1 s2 H1 H2.
generalize dependent s1.
induction H2.
- intros.
  rewrite eps_right.
  auto.
- intros.
  rewrite concat_assoc.
  auto using t_seq.
Qed.

Theorem mparen2lparen : forall s:T, mparen s -> lparen s.
Proof.
intros s H.
induction H.
- auto using l_eps.
- rewrite <- (eps_right RPs).
  auto using l_eps, l_seq.
- auto using lparen_concat.
Qed.

Theorem lparen2mparen : forall s:T, lparen s -> mparen s.
Proof.
intros s H.
induction H.
- auto using m_eps.
- rewrite concat_assoc.
  rewrite concat_assoc.
  rewrite <- (concat_assoc LPs s1 RPs).
  auto using m_par, m_seq.
Qed.

Theorem mparen2tparen : forall s:T, mparen s -> tparen s.
Proof.
intros s H.
induction H.
- auto using t_eps.
- rewrite <- (eps_left (LPs ++ s ++ RPs)).
  auto using t_eps, t_seq.
- auto using tparen_concat.
Qed.

Theorem tparen2lparen : forall s:T, tparen s -> lparen s.
Proof.
intros s H.
induction H.
- auto using l_eps.
- assert (lparen (LPs ++ s2 ++ RPs)).
  -- rewrite <- (eps_right (LPs ++ s2 ++ RPs)).
     rewrite <- concat_assoc.
     rewrite <- concat_assoc.
     auto using l_seq, l_eps.
  -- auto using lparen_concat.
Qed.

End Paren.
