(** Propositional truncation and its derived rules. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Export HSet.
From Bonak.Lib Require Import Logic Tactics SigT Equiv Funext.
Import Logic.EqNotations.

Set Primitive Projections.
Set Universe Polymorphism.

Local Definition transport@{u v} {A: Type@{u}} (P: A -> Type@{v})
  {x y: A} (e: x = y) (a: P x): P y :=
  match e with eq_refl => a end.

Module Type PropositionalTruncation.
  Polymorphic Parameter merely@{u}: Type@{u} -> Type@{u}.
  Polymorphic Parameter merelyProp@{u +}: forall A: Type@{u}, IsHProp (merely@{u} A).
  Polymorphic Parameter tr@{u}: forall {A: Type@{u}}, A -> merely@{u} A.
  Polymorphic Parameter trRec@{u v +}: forall {A: Type@{u}} {B: Type@{v}},
    IsHProp B -> (A -> B) -> merely@{u} A -> B.

End PropositionalTruncation.

Module TruncationFacts (T: PropositionalTruncation).
  Import T.
  Set Universe Polymorphism.

  Lemma trRecBeta {A B: Type} (h: IsHProp B) (f: A -> B) (a: A):
    trRec h f (tr a) = f a.
  Proof. now apply h. Qed.

  Definition trInd {A: Type} (P: merely A -> Type)
    (h: forall x, IsHProp (P x)) (f: forall a, P (tr a)) (x: merely A): P x :=
    trRec (h x)
      (fun a => transport P (merelyProp A (tr a) x) (f a)) x.

  Lemma trIndBeta {A: Type} (P: merely A -> Type)
    (h: forall x, IsHProp (P x)) (f: forall a, P (tr a)) (a: A):
    trInd P h f (tr a) = f a.
  Proof. now apply h. Qed.

  Definition trMap {A B: Type} (f: A -> B): merely A -> merely B :=
    trRec (merelyProp B) (fun a => tr (f a)).

  Definition IsSurjective {A B: Type} (f: A -> B): Type :=
    forall b, merely {a: A &T f a = b}.

End TruncationFacts.

(** A set cover is a map from an h-set with merely inhabited fibers. *)
Module SetCovers (T: PropositionalTruncation).
  Module TF := TruncationFacts T.

  Definition SetCover (X: Type): Type :=
    {S: HSet &T {p: S -> X &T TF.IsSurjective p}}.
End SetCovers.
