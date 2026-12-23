Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics SigT HSet Equiv Truncation Replacement.
From Bonak.Category Require Import Category HSetCat FunctorUnivalence Full
  Factorization Yoneda WeakEquivalence.
Set Primitive Projections.
Set Universe Polymorphism.

Set Universe Minimization ToSet.
Unset Keyed Unification.

(** Isomorphisms of presheaves represent their paths. They live in the
    universe of the objects and arrows of the category. *)
Definition presheafPaths (C: Category):
  SmallPaths (fun P Q: Functor (Op C) HSetCat =>
    Iso (functorCategory (Op C) HSetCat) P Q) :=
  fun P Q => symEquiv
    (idToIsoEquiv (functorCategoryUnivalence hsetCategoryUnivalence) P Q).

(** Rezk completion as the image of the Yoneda embedding. The objects are
    the small image of the map sending an object to its representable
    presheaf, so they stay in the universe of the category. The embedding
    into presheaves makes the full category univalent. *)
Module CategoryCompletion (T: PropositionalTruncation).
  Import T.
  Module W := CategoryWeakEquivalences T.
  Import W W.TF.
  Set Universe Polymorphism.

  Definition completionObj (C: Category): Type :=
    image (representable C) (presheafPaths C).

  Definition completionPresheaf (C: Category):
    completionObj C -> Functor (Op C) HSetCat :=
    imageInc (representable C) (presheafPaths C).

  Definition completionCategory (C: Category): Category :=
    fullCategory (functorCategory (Op C) HSetCat) (completionPresheaf C).

  Definition completionUnivalence (C: Category):
    IsUnivCategory (completionCategory C) :=
    embeddingCategoryUnivalence _
      (functorCategoryUnivalence hsetCategoryUnivalence) _
      (imageEmbedding (representable C) (presheafPaths C)).

  Definition completionUnit (C: Category): Functor C (completionCategory C) :=
    factorFunctor (yoneda C) (completionPresheaf C)
      (imageUnit (representable C) (presheafPaths C))
      (imageFactor (representable C) (presheafPaths C)).

  Definition completionUnitFullyFaithful (C: Category):
    FullyFaithful (completionUnit C) :=
    factorFullyFaithful (yoneda C) _ _ _ (yonedaFullyFaithful C).

  Definition completionUnitEssentiallySurjective (C: Category):
    EssentiallySurjective (completionUnit C).
  Proof.
    refine (imageInd (representable C) (presheafPaths C) _
      (fun y => merelyProp _) _).
    intro a. now exact (tr (a; idToIso eq_refl)).
  Defined.

  Definition completionUnitWeak (C: Category): IsWeakEquivalence (completionUnit C) :=
    (completionUnitFullyFaithful C; completionUnitEssentiallySurjective C).
End CategoryCompletion.
