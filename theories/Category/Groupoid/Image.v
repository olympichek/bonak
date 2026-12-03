(** Completion of a groupoid represented fully faithfully in the paths of a
    1-type. Its full image inherits univalence from the path groupoid. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics SigT Equiv Truncation HGpd.
From Bonak.Category Require Import Groupoid Full.
From Bonak.Category.Groupoid Require Import Path WeakEquivalence.
Set Primitive Projections.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Module GroupoidImages (Tr: PropositionalTruncation).
  Import Tr.
  Module W := WeakEquivalences Tr.
  Import W W.TF.

  Section Image.
  Context (G: Groupoid) (X: HGpd) (F: Functor G (pathGpd X)).

  Local Definition represented (x: X) := merely {a: G.(CObj) &T F.(fobj) a = x}.

  Definition imageGroupoid: UnivGroupoid.
  Proof.
    refine {| univGroupoid := {| groupoid := subtypeCategory (pathCat X) represented;
      groupoidInvertibility := _ |};
      groupoidUnivalence := subtypeCategoryUnivalence (pathCat X)
        (groupoidUnivalence (pathGpd X)) represented (fun x => merelyProp _) |}.
    intros a b f. apply (@Build_IsInvertible _ a b f (eq_sym f)).
    - now apply eq_trans_sym_inv_r.
    - now apply eq_trans_sym_inv_l.
  Defined.

  Definition imageUnit: Functor G imageGroupoid :=
    {| fobj a := (F.(fobj) a; tr (a; eq_refl)); fhom a b f := F.(fhom) f;
       fid := F.(fid); fcomp := @fcomp _ _ F |}.

  Definition imageUnitWeak (ff: FullyFaithful F): IsWeakEquivalence imageUnit :=
    @Build_IsWeakEquivalence G imageGroupoid imageUnit ff (fun z => z.2).

  Definition imageInclusion: Functor imageGroupoid (pathGpd X) :=
    {| fobj z := z.1; fhom a b f := f;
       fid a := eq_refl; fcomp a b c f g := eq_refl |}.

  Definition coveredImageInclusionWeak (cover: IsSurjective F.(fobj)):
    IsWeakEquivalence imageInclusion.
  Proof.
    refine (@Build_IsWeakEquivalence imageGroupoid (pathGpd X) imageInclusion
      (fun a b => idEquiv.(eqvIsEquiv)) _).
    intro x. refine (trMap _ (cover x)). intros [s e].
    now exact ((imageUnit.(fobj) s); e).
  Defined.
  End Image.

  (** A source with objects at [u] represented in a 1-type at [u]
      has an image whose carrier also lives at [u]. *)
  Definition imageType@{u +} (G: Groupoid@{_ u _}) (X: HGpd@{u})
    (F: Functor G (pathGpd X)): HGpd@{u} :=
    gobj (imageGroupoid G X F).
End GroupoidImages.
