(** Propositional truncation, its derived rules, and a construction from
    propositional resizing. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Export HSet.
From Bonak.Lib Require Import Logic Tactics SigT Equiv Funext.
Import Logic.EqNotations.

Set Primitive Projections.
Set Universe Polymorphism.

Local Definition transport@{u v} {A: Type@{u}} (P: A -> Type@{v})
  {x y: A} (e: x = y) (a: P x): P y :=
  match e with eq_refl => a end.

Monomorphic Universe smallTypes.
Monomorphic Constraint Set < smallTypes.

(** Every homotopy proposition has an equivalent representative in [Set]. *)
Polymorphic Axiom propositionalResizing@{u}:
  forall (P: Type@{u}), IsHProp P ->
    @sigT@{smallTypes u} Set (fun Q => Equiv@{Set u} Q P).

Local Definition resizedProp@{u} {P: Type@{u}} {Q: Set}
  (e: Equiv@{Set u} Q P) (h: IsHProp P): IsHProp@{Set} Q :=
  fun x y => @eqvInj@{Set u Set Set Set} Q P e x y (h (e x) (e y)).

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

(** For each small proposition [P], resize the space of maps into [P].
    The Church encoding can then quantify over [P] without raising its
    universe as the input type grows. Resizing the encoding gives the
    truncation a small carrier. *)
Module ImpredicativeTruncation <: PropositionalTruncation.
  Local Definition resizedMaps@{u} (A: Type@{u}) (P: Set) (h: IsHProp@{Set} P) :=
    propositionalResizing@{u} (A -> P) (fun f g =>
      functional_extensionality_dep@{u Set u} f g (fun a => h (f a) (g a))).

  Local Definition church@{u} (A: Type@{u}): Type@{smallTypes} :=
    forall (P: Set) (h: IsHProp@{Set} P), (resizedMaps@{u} A P h).1 -> P.

  Local Lemma churchProp@{u} (A: Type@{u}): IsHProp@{smallTypes} (church@{u} A).
  Proof.
    intros x y. apply functional_extensionality_dep@{smallTypes Set smallTypes}; intro P.
    apply functional_extensionality_dep@{Set Set Set}; intro h.
    apply functional_extensionality_dep@{Set Set Set}; intro f. now apply h.
  Qed.

  Local Definition resizedChurch@{u} (A: Type@{u}) :=
    propositionalResizing@{smallTypes} (church@{u} A) (churchProp@{u} A).

  Polymorphic Definition merely@{u} (A: Type@{u}): Type@{u} :=
    (resizedChurch@{u} A).1.

  Polymorphic Definition merelyProp@{u} (A: Type@{u}): IsHProp@{u} (merely@{u} A) :=
    resizedProp@{smallTypes} (resizedChurch@{u} A).2 (churchProp@{u} A).

  Polymorphic Definition tr@{u} {A: Type@{u}} (a: A): merely@{u} A :=
    invEq (resizedChurch@{u} A).2 (fun P h f => (resizedMaps@{u} A P h).2 f a).

  Polymorphic Definition trRec@{u v} {A: Type@{u}} {B: Type@{v}}
    (h: IsHProp@{v} B) (f: A -> B) (x: merely@{u} A): B :=
    let b := propositionalResizing@{v} B h in
    let h' := resizedProp@{v} b.2 h in
    b.2 ((resizedChurch@{u} A).2 x b.1 h'
      (invEq (resizedMaps@{u} A b.1 h').2 (fun a => invEq b.2 (f a)))).
End ImpredicativeTruncation.
