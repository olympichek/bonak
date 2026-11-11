(** Strictification of groupoid face presentations. The completion of
    strict groupoid presentations is the completion of strict diagrams on
    the semi-shape category, transported along the equivalences between
    presentations and presheaves. The completed and promoted diagrams
    are compared in their common carrier universe. The fibers over
    promoted presentations are merely inhabited exactly when sets cover
    1-types. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics.
From Bonak.Lib Require Import HSet SigT Equiv Truncation.
From Bonak.Category Require Import Category.
From Bonak.Category.Bicategory Require Import Pseudofunctor LocallyDiscrete HGpdBicat.
From Bonak.Presheaf Require Import νSemiShape.
From Bonak.Presheaf.Strictification Require Import DiagramCompletion
  Strictification Transport.
From Bonak.Presentation.PresheafEquiv.StrictGpd Require Import Correspondence.
From Bonak.Presentation.PresheafEquiv.Gpd Require Import Correspondence.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Module PresentationStrictification (Tr: PropositionalTruncation)
  (Complete: CompletionDiagramsSig Tr).
  Import Tr.
  Module Presheaf := PresheafStrictification Tr Complete.
  Module Covers := Presheaf.Covers.
  Module CT := CompletionTransport Tr.

  Definition completePresentationDiagram@{v +} (arity: HSet)
    (P: νStrictGpdPresentation arity):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    Complete.completeDiagram (pshEquivFunctor arity P).

  Definition promotePresentationDiagram@{v +} (arity: HSet)
    (Q: νGpdPresentation arity):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    Presheaf.promoteDiagram (pshGpdEquivPsf arity Q).

  Definition completePresentationDiagramCoverEquiv (arity: HSet):
    Equiv (forall Q: νGpdPresentation arity,
      merely {P: νStrictGpdPresentation arity &T
        completePresentationDiagram arity P = promotePresentationDiagram arity Q})
      Covers.SetsCover1Types.
  Proof.
    refine (compEquiv (CT.transportMapCoverEquiv (pshEquivFunctor arity)
      (pshGpdEquivPsf arity) idEquiv Complete.completeDiagram Presheaf.promoteDiagram) _).
    now exact (Presheaf.completeDiagramSurjectiveCoverEquiv arity).
  Defined.

  Section LargeTarget.
  Context (arity: HSet) {T: Type}
    (eT: Equiv T (Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat)).

  Local Definition completePresentationIn: νStrictGpdPresentation arity -> T :=
    CT.transportMap (pshEquivFunctor arity) eT Complete.completeDiagram.

  Local Definition promotePresentationIn: νGpdPresentation arity -> T :=
    CT.transportMap (pshGpdEquivPsf arity) eT Presheaf.promoteDiagram.

  Local Definition completePresentationInCoverEquiv:
    Equiv (forall Q: νGpdPresentation arity,
      merely {P: νStrictGpdPresentation arity &T
        completePresentationIn P = promotePresentationIn Q})
      Covers.SetsCover1Types :=
    compEquiv (CT.transportMapCoverEquiv (pshEquivFunctor arity) (pshGpdEquivPsf arity)
      eT Complete.completeDiagram Presheaf.promoteDiagram)
      (Presheaf.completeDiagramSurjectiveCoverEquiv arity).
  End LargeTarget.

  Definition completePresentation@{v +} (arity: HSet):
    νStrictGpdPresentation arity -> νGpdPresentation@{_ v _ _ _ _} arity :=
    completePresentationIn arity (pshGpdEquivPsf arity).

  Definition promotePresentation@{v +} (arity: HSet):
    νGpdPresentation arity -> νGpdPresentation@{_ v _ _ _ _} arity :=
    promotePresentationIn arity (pshGpdEquivPsf arity).

  Definition completePresentationSurjectiveCoverEquiv (arity: HSet):
    Equiv (forall Q: νGpdPresentation arity,
      merely {P: νStrictGpdPresentation arity &T
        completePresentation arity P = promotePresentation arity Q})
      Covers.SetsCover1Types :=
    completePresentationInCoverEquiv arity (pshGpdEquivPsf arity).
End PresentationStrictification.
