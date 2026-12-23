(** The replacement axiom: a map from a small type into a type with small
    identity types has a small image. Propositional truncation is the image
    of the map to the unit type. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Export Truncation.
From Bonak.Lib Require Import Logic Tactics SigT Equiv.

Set Primitive Projections.
Set Universe Polymorphism.

(** An embedding induces equivalences of identity types. *)
Definition IsEmbedding@{u v} {A: Type@{u}} {B: Type@{v}} (f: A -> B) :=
  forall x y: A, IsEquiv (@f_equal A B f x y).

(** The identity types of [X] have representatives [Id x y] in the
    universe [u]. *)
Definition SmallPaths@{u v} {X: Type@{v}} (Id: X -> X -> Type@{u}) :=
  forall x y: X, Equiv@{u v} (Id x y) (x = y).

(** The image of [f] lives in the universe [u] of its domain. The map [f]
    factors as [imageUnit] followed by the embedding [imageInc], and
    [imageInd] is the induction principle of a surjection: a family of
    propositions over the image holds as soon as it holds on [imageUnit].
    The universe of the family is independent of [u] and [v].

    With pushouts this factorization is a theorem, by the join
    construction of Rijke (https://arxiv.org/abs/1701.07538). *)
Axiom image@{u v}: forall {A: Type@{u}} {X: Type@{v}} (f: A -> X)
  {Id: X -> X -> Type@{u}}, SmallPaths@{u v} Id -> Type@{u}.
Axiom imageUnit@{u v}: forall {A: Type@{u}} {X: Type@{v}} (f: A -> X)
  {Id: X -> X -> Type@{u}} (s: SmallPaths@{u v} Id), A -> image f s.
Axiom imageInc@{u v}: forall {A: Type@{u}} {X: Type@{v}} (f: A -> X)
  {Id: X -> X -> Type@{u}} (s: SmallPaths@{u v} Id), image f s -> X.
Axiom imageFactor@{u v}: forall {A: Type@{u}} {X: Type@{v}} (f: A -> X)
  {Id: X -> X -> Type@{u}} (s: SmallPaths@{u v} Id) (a: A),
  imageInc f s (imageUnit f s a) = f a.
Axiom imageEmbedding@{u v}: forall {A: Type@{u}} {X: Type@{v}} (f: A -> X)
  {Id: X -> X -> Type@{u}} (s: SmallPaths@{u v} Id), IsEmbedding (imageInc f s).
Axiom imageInd@{u v w}: forall {A: Type@{u}} {X: Type@{v}} (f: A -> X)
  {Id: X -> X -> Type@{u}} (s: SmallPaths@{u v} Id) (P: image f s -> Type@{w}),
  (forall i, IsHProp (P i)) -> (forall a, P (imageUnit f s a)) -> forall i, P i.

Definition unitPaths@{u}: SmallPaths@{u Set} (fun _ _: unit => unit: Type@{u}).
Proof.
  intros x y.
  refine (qinvEquiv (fun _ => match x, y with tt, tt => eq_refl end)
    (fun _ => tt) _ _).
  - now intros [].
  - intro p. destruct p. now destruct x.
Defined.

(** The truncation of [A] is the image of the map from [A] to the unit
    type. An embedding into the unit type has a propositional domain. *)
Module ReplacementTruncation <: PropositionalTruncation.
  Local Definition toUnit@{u} (A: Type@{u}) (a: A): unit := tt.

  Polymorphic Definition merely@{u} (A: Type@{u}): Type@{u} :=
    image@{u Set} (toUnit A) unitPaths@{u}.

  Polymorphic Definition merelyProp@{u +} (A: Type@{u}): IsHProp (merely@{u} A).
  Proof.
    intros x y.
    refine ((imageEmbedding (toUnit A) unitPaths x y).(linv) _).
    now destruct (imageInc (toUnit A) unitPaths x),
      (imageInc (toUnit A) unitPaths y).
  Defined.

  Polymorphic Definition tr@{u} {A: Type@{u}} (a: A): merely@{u} A :=
    imageUnit (toUnit A) unitPaths a.

  Polymorphic Definition trRec@{u v +} {A: Type@{u}} {B: Type@{v}}
    (h: IsHProp B) (f: A -> B) (x: merely@{u} A): B :=
    imageInd (toUnit A) unitPaths (fun _ => B) (fun _ => h) f x.
End ReplacementTruncation.
