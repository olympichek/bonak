(** Strictification of matching sequences. The completion of matching
    sequences of strict groupoids is the completion of strict diagrams on
    the semi-shape category, transported along the equivalences between
    matching sequences and presheaves. The completion lives in a larger
    universe. Its fibers over promoted matching sequences are merely
    inhabited exactly when sets cover 1-types. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics HSet SigT Equiv Truncation.
From Bonak.Category Require Import Category.
From Bonak.Category.Bicategory Require Import Pseudofunctor LocallyDiscrete HGpdBicat.
From Bonak.Presheaf Require Import νSemiShape.
From Bonak.Presheaf.Strictification Require Import DiagramCompletion
  Strictification Transport.
From Bonak.Reedy Require Import MatchingSystem.
From Bonak.Reedy.StrictGpd Require Import Reedy.
From Bonak.Reedy.Gpd Require Import Reedy.
From Bonak.Reedy.PresheafEquiv.StrictGpd Require Import Correspondence.
From Bonak.Reedy.PresheafEquiv.Gpd Require Import Correspondence.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Module ReedyStrictification (Tr: PropositionalTruncation)
  (Complete: CompletionDiagramsSig Tr).
  Import Tr.
  Module Presheaf := PresheafStrictification Tr Complete.
  Module Covers := Presheaf.Covers.
  Module CT := CompletionTransport Tr.

  Section MatchingComparison.
  Context (arity: HSet).

  Local Abbreviation strictComparison := (matchingSeqEquivFunctor arity).
  Local Abbreviation weakComparison := (matchingSeqEquivPseudofunctor arity).

  Definition completeMatchingSeqDiagram@{v +} (P: MatchingSeq (strictGpdSystem arity)):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    Complete.completeDiagram (strictComparison P).

  Definition promoteMatchingSeqDiagram@{v +} (Q: MatchingSeq (gpdSystem arity)):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    Presheaf.promoteDiagram (weakComparison Q).

  Definition completeMatchingSeqDiagramCoverEquiv:
    Equiv (forall Q: MatchingSeq (gpdSystem arity),
      merely {P: MatchingSeq (strictGpdSystem arity) &T
        completeMatchingSeqDiagram P = promoteMatchingSeqDiagram Q})
      Covers.SetsCover1Types.
  Proof.
    simple refine (qinvEquiv _ _ _ _).
    - intro h. apply (Presheaf.completeDiagramSurjectiveCovers (arity := arity)).
      intro Q. refine (Presheaf.TF.trMap _ (h (invEq weakComparison Q))).
      intros [P e]. exists (strictComparison P).
      now exact (e • f_equal Presheaf.promoteDiagram (secEq weakComparison Q)).
    - intros covers Q.
      refine (Presheaf.TF.trMap _
        (Presheaf.completeDiagramSurjective covers (weakComparison Q))).
      intros [P e]. exists (invEq strictComparison P).
      now exact (f_equal Complete.completeDiagram (secEq strictComparison P) • e).
    - intro. now apply (piHProp (fun Q => merelyProp _)).
    - intro. now apply (piHProp (fun X => merelyProp _)).
  Defined.

  End MatchingComparison.

  Section LargeTarget.
  Context (arity: HSet) {T: Type}
    (eT: Equiv T (Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat)).

  Definition completeMatchingSeqIn: MatchingSeq (strictGpdSystem arity) -> T :=
    CT.transportMap (matchingSeqEquivFunctor arity) eT Complete.completeDiagram.

  Definition promoteMatchingSeqIn: MatchingSeq (gpdSystem arity) -> T :=
    CT.transportMap (matchingSeqEquivPseudofunctor arity) eT Presheaf.promoteDiagram.

  Definition completeMatchingSeqInCoverEquiv:
    Equiv (forall Q: MatchingSeq (gpdSystem arity),
      merely {P: MatchingSeq (strictGpdSystem arity) &T
        completeMatchingSeqIn P = promoteMatchingSeqIn Q})
      Covers.SetsCover1Types :=
    compEquiv (CT.transportMapCoverEquiv (matchingSeqEquivFunctor arity)
      (matchingSeqEquivPseudofunctor arity) eT
      Complete.completeDiagram Presheaf.promoteDiagram)
      (Presheaf.completeDiagramSurjectiveCoverEquiv arity).
  End LargeTarget.

  Definition completeMatchingSeq (arity: HSet):
    MatchingSeq (strictGpdSystem arity) ->
    MatchingSeq (Reedy.UniversePolymorphic.gpdSystem arity) :=
    completeMatchingSeqIn arity (Correspondence.UniversePolymorphic.matchingSeqEquivPseudofunctor arity).

  Definition promoteMatchingSeq (arity: HSet):
    MatchingSeq (gpdSystem arity) -> MatchingSeq (Reedy.UniversePolymorphic.gpdSystem arity) :=
    promoteMatchingSeqIn arity (Correspondence.UniversePolymorphic.matchingSeqEquivPseudofunctor arity).

  Definition completeMatchingSeqSurjectiveCoverEquiv (arity: HSet):
    Equiv (forall Q: MatchingSeq (gpdSystem arity),
      merely {P: MatchingSeq (strictGpdSystem arity) &T
        completeMatchingSeq arity P = promoteMatchingSeq arity Q})
      Covers.SetsCover1Types :=
    completeMatchingSeqInCoverEquiv arity
      (Correspondence.UniversePolymorphic.matchingSeqEquivPseudofunctor arity).
End ReedyStrictification.
