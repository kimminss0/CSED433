(*
  CSE-433 Logic in Computer Science, POSTECH (gla@postech.ac.kr)
    --- Inductive Predicate

  The handin directory is programming2.postech.ac.kr:/home/class/cs433/handin/<HemosID>/.
 *)

Section InductivPredicate.

Inductive nat : Set :=
| O : nat
| S : nat -> nat.

Inductive lt : nat -> nat -> Prop :=
| lt_O : forall n:nat, lt O (S n)
| lt_S : forall (m:nat) (n:nat), lt m n -> lt (S m) (S n).

Inductive eq : nat -> nat -> Prop :=
| eq_O : eq O O
| eq_S : forall (m n:nat), eq m n -> eq (S m) (S n).

(**********)
(* Part 1 *)
(**********)

Lemma lt_one_two : lt (S O) (S (S O)).
Proof.
apply lt_S.
apply lt_O.
Qed.

Lemma no_lt_zero : forall (m:nat), ~(lt m O).
Proof.
intros m H.
induction m; inversion H.
Qed.

Lemma exists_greater : forall (x:nat), exists y:nat, lt x y.
Proof.
(* use nat_ind; do not use elim/induction. *)
apply nat_ind.
- exists (S O).
  apply lt_O.
- intros.
  destruct H as [y].
  exists (S y).
  apply lt_S.
  assumption.
Qed.

Lemma exists_greater' : forall (x:nat), exists y:nat, lt x y.
Proof.
intro x.
exists (S x).
induction x.
- apply lt_O.
- apply lt_S.
  assumption.
Qed.

Lemma eq_nat : forall x:nat, eq x x.
Proof.
(* use nat_ind; do not use elim/induction. *)
apply nat_ind.
- apply eq_O.
- intros.
  apply eq_S.
  assumption.
Qed.

Lemma eq_nat' : forall x:nat, eq x x.
Proof.
intro x.
induction x.
- apply eq_O.
- apply eq_S.
  assumption.
Qed.

Lemma eq_trans : forall (x y z:nat), eq x y -> eq y z -> eq x z.
Proof.
intros x y z H1 H2.
generalize dependent z.
induction H1.
- intros.
  assumption.
- intros.
  inversion H2.
  apply eq_S.
  apply IHeq.
  apply H0.
Qed.

Lemma eq_succ : forall x:nat, ~(eq x O) -> exists y:nat, eq (S y) x.
Proof.
intros.
induction x.
- exfalso.
  apply H.
  apply eq_O.
- exists x.
  apply eq_S.
  apply eq_nat.
Qed.

(**********)
(* Part 2 *)
(**********)

Inductive le : nat -> nat -> Prop :=
| le_n : forall n, le n n
| le_S : forall (m n:nat), le m n -> le m (S n).

Lemma le_zero : forall n:nat, le O n.
Proof.
intro n.
induction n.
- apply le_n.
- apply le_S.
  apply IHn.
Qed.

Lemma le_n_S : forall n m:nat, le n m -> le (S n) (S m).
Proof.
(* use le_ind; do not use elim/induction. *)
apply le_ind.
- intro. apply le_n.
- intros m n H1 H2.
  apply le_S.
  apply H2.
Qed.

Lemma lt_le : forall (m n:nat), lt m n -> le m n.
Proof.
(* use lt_ind; do not use elim/induction. *)
apply lt_ind.
- intro n.
  apply le_S.
  induction n.
  -- apply le_n.
  -- apply le_S.
     apply IHn.
- intros m n H1 H2.
  apply (le_n_S m n).
  apply H2.
Qed.

Lemma lt_le' : forall (m n:nat), lt m n -> le m n.
Proof.
intros m n H.
induction H.
- apply le_zero.
- apply (le_n_S m n).
  apply IHlt.
Qed.

(**********)
(* Part 3 *)
(**********)

Lemma lt_succ : forall (m n:nat), lt m n -> lt m (S n).
Proof.
intros m n H.
induction H.
- apply lt_O.
- apply lt_S.
  apply IHlt.
Qed.

Lemma eq_lt : forall (m n:nat), eq m n -> lt m (S n).
Proof.
intros m n H.
induction H.
- apply lt_O.
- apply lt_S.
  apply IHeq.
Qed.

Theorem le_lt_eq : forall (m n:nat), le m n -> lt m n \/ eq m n.
Proof.
intros m n H.
induction H.
- right.
  apply eq_nat.
- destruct IHle as [H1 | H2].
  -- left. apply lt_succ. apply H1.
  -- left. apply eq_lt. apply H2.
Qed.

(**********)
(* Part 4 *)
(**********)

Inductive le' (n:nat) : nat -> Prop :=
| le_n' : le' n n
| le_S' : forall m:nat, le' n m -> le' n (S m).

Lemma le_le' : forall (m n:nat), le m n -> le' m n.
Proof.
intros m n H.
induction H.
- apply le_n'.
- apply le_S'.
  apply IHle.
Qed.

Lemma le'_le : forall (m n:nat), le' m n -> le m n.
Proof.
intros m n H.
induction H.
- apply le_n.
- apply le_S.
  apply IHle'.
Qed.

End InductivPredicate.
