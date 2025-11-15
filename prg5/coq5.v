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
Qed.

Lemma no_lt_zero : forall (m:nat), ~(lt m O).
Proof.
Qed.

Lemma exists_greater : forall (x:nat), exists y:nat, lt x y.
Proof.
(* use nat_ind; do not use elim/induction. *)
Qed.

Lemma exists_greater' : forall (x:nat), exists y:nat, lt x y.
Proof.
Qed.

Lemma eq_nat : forall x:nat, eq x x.
Proof.
(* use nat_ind; do not use elim/induction. *)
Qed.

Lemma eq_nat' : forall x:nat, eq x x.
Proof.
Qed.

Lemma eq_trans : forall (x y z:nat), eq x y -> eq y z -> eq x z.
Proof.
Qed.

Lemma eq_succ : forall x:nat, ~(eq x O) -> exists y:nat, eq (S y) x.
Proof.
Qed.

(**********)
(* Part 2 *)
(**********) 

Inductive le : nat -> nat -> Prop :=
| le_n : forall n, le n n
| le_S : forall (m n:nat), le m n -> le m (S n).

Lemma le_zero : forall n:nat, le O n.
Proof.
Qed.

Lemma le_n_S : forall n m:nat, le n m -> le (S n) (S m).
Proof.
(* use le_ind; do not use elim/induction. *)
Qed.

Lemma lt_le : forall (m n:nat), lt m n -> le m n.
Proof.
(* use lt_ind; do not use elim/induction. *)
Qed.

Lemma lt_le' : forall (m n:nat), lt m n -> le m n.
Proof.
Qed.

(**********)
(* Part 3 *)
(**********) 

Lemma lt_succ : forall (m n:nat), lt m n -> lt m (S n).
Proof.
Qed.

Lemma eq_lt : forall (m n:nat), eq m n -> lt m (S n).
Proof.
Qed.

Theorem le_lt_eq : forall (m n:nat), le m n -> lt m n \/ eq m n.
Proof.
Qed.

(**********)
(* Part 4 *)
(**********) 

Inductive le' (n:nat) : nat -> Prop :=
| le_n' : le' n n
| le_S' : forall m:nat, le' n m -> le' n (S m).

Lemma le_le' : forall (m n:nat), le m n -> le' m n.
Proof.
Qed.

Lemma le'_le : forall (m n:nat), le' m n -> le m n.
Proof.
Qed.

End InductivPredicate. 


