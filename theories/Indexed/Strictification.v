(** Strictification of the ν-groupoid towers. The completion is transported
    along the equivalences between towers and matching sequences. The
    completed strict tower and the promoted weak tower are compared in
    the universe of completion diagrams. These fibers are merely inhabited
    exactly when sets cover 1-types. A coherent levelwise weak equivalence
    presents a weak diagram in its own carrier universe. Transporting
    that diagram along the weak correspondence gives an indexed tower.

    The fixed indexed Yoneda map requires room above the strict hom
    universe. The chart cover theorem uses the paths of the given weak
    levels as strict homs. Use [completeνStrictGpdsDiagram] to compare
    Yoneda completion with covered charts in a common larger universe. If
    a small presentation is supplied, [completePresented] returns a tower
    at the fixed weak levels. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics.
From Bonak.Lib Require Import HSet SigT Equiv Truncation.
From Bonak.Presheaf.Strictification Require Import DiagramCompletion Transport.
From Bonak.Reedy Require Import MatchingSystem Strictification.
From Bonak.Category Require Import Category.
From Bonak.Category.Bicategory Require Import Pseudofunctor LocallyDiscrete HGpdBicat.
From Bonak.Presheaf Require Import νSemiShape.
From Bonak.Reedy.StrictGpd Require Import Reedy.
From Bonak.Reedy.Gpd Require Import Reedy.
From Bonak.Reedy.PresheafEquiv.Gpd Require Import Correspondence.
From Bonak.Reedy.PresheafEquiv.StrictGpd Require Import Correspondence.
From Bonak.Indexed.StrictGpd Require Import Layer νStrictGpd.
From Bonak.Indexed.Gpd Require Import Layer νGpd.
From Bonak.Indexed.ReedyEquiv.StrictGpd Require ReedyCorrespondence.
From Bonak.Indexed.ReedyEquiv.Gpd Require ReedyCorrespondence.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Module IndexedStrictification (Tr: PropositionalTruncation)
  (Complete: CompletionDiagramsSig Tr).
  Import Tr Logic.EqNotations.
  Module Reedy := ReedyStrictification Tr Complete.
  Module Covers := Reedy.Covers.
  Module CT := CompletionTransport Tr.

  Section IndexedComparison.
  Context (arity: HSet) {S U: Type}
    (eS: Equiv S (MatchingSeq (strictGpdSystem arity)))
    (eU: Equiv U (MatchingSeq (gpdSystem arity))).

  Local Abbreviation strictDiagram :=
    (compEquiv eS (matchingSeqEquivFunctor arity)).
  Local Abbreviation weakDiagram :=
    (compEquiv eU (matchingSeqEquivPseudofunctor arity)).

  (** The comparison carrier universe is shared by completion and promotion. *)
  Local Definition completeIndexedDiagram@{v +} (P: S):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    Complete.completeDiagram (strictDiagram P).

  Local Definition promoteIndexedDiagram@{v +} (Q: U):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    Reedy.Presheaf.promoteDiagram (weakDiagram Q).

  Local Definition completeIndexedDiagramCoverEquiv:
    Equiv (forall Q: U, merely {P: S &T
      completeIndexedDiagram P = promoteIndexedDiagram Q})
      Covers.SetsCover1Types.
  Proof.
    refine (compEquiv (CT.transportMapCoverEquiv strictDiagram weakDiagram idEquiv
      Complete.completeDiagram Reedy.Presheaf.promoteDiagram) _).
    now exact (Reedy.Presheaf.completeDiagramSurjectiveCoverEquiv arity).
  Defined.

  Definition indexedPresentation (P: S) (Q: U) :=
    Reedy.Presheaf.Presents (strictDiagram P) (weakDiagram Q).

  (** An evaluation into a given small diagram supplies the completion
      witness on the indexed tower recovered by the weak correspondence. *)
  Definition completeIndexedPresentation (P: S)
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat)
    (w: Reedy.Presheaf.Presents (strictDiagram P) Q):
    {Y: U &T indexedPresentation P Y}.
  Proof.
    exists (invEq weakDiagram Q).
    exact (rew [fun D => Reedy.Presheaf.Presents (strictDiagram P) D]
      eq_sym (secEq weakDiagram Q) in w).
  Defined.

  Definition indexedPresentationCoverEquiv:
    Equiv (forall Q: U, merely {P: S &T indexedPresentation P Q})
      Covers.SetsCover1Types :=
    compEquiv (CT.transportPresentation strictDiagram weakDiagram Reedy.Presheaf.Presents)
      (Reedy.Presheaf.presentationsCoverEquiv arity).
  End IndexedComparison.

  Module Simplicial.
    Local Abbreviation strictEquiv :=
      StrictGpd.ReedyCorrespondence.ReedyCorrespondenceSimplicial.νStrictGpdsEquivMatchingSeq.
    Local Abbreviation weakEquiv :=
      ReedyEquiv.Gpd.ReedyCorrespondence.ReedyCorrespondenceSimplicial.νGpdsEquivMatchingSeq.

    Definition completeνStrictGpds
      (P: νStrictGpdSimplicial.νStrictGpds): νGpdSimplicial.νGpds :=
      Reedy.completeMatchingSeqIn SimplicialLayer.arity
        (compEquiv weakEquiv (matchingSeqEquivPseudofunctor SimplicialLayer.arity))
        (strictEquiv P).

    Definition completeνStrictGpdsDiagram@{v +} (P: νStrictGpdSimplicial.νStrictGpds):
      Pseudofunctor (locallyDiscrete (Op (νSemiShape SimplicialLayer.arity)))
        HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
      completeIndexedDiagram SimplicialLayer.arity strictEquiv P.

    Definition promoteνGpdsDiagram@{v +} (Q: νGpdSimplicial.νGpds):
      Pseudofunctor (locallyDiscrete (Op (νSemiShape SimplicialLayer.arity)))
        HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
      promoteIndexedDiagram SimplicialLayer.arity weakEquiv Q.

    Lemma completeνStrictGpdsDiagramSpec (P: νStrictGpdSimplicial.νStrictGpds):
      matchingSeqEquivPseudofunctor SimplicialLayer.arity (weakEquiv (completeνStrictGpds P))
      = completeνStrictGpdsDiagram P.
    Proof.
      now apply (secEq (compEquiv weakEquiv (matchingSeqEquivPseudofunctor SimplicialLayer.arity))).
    Defined.

    Definition completeνStrictGpdsSurjectiveCoverEquiv:
      Equiv (forall Q: νGpdSimplicial.νGpds, merely {P: νStrictGpdSimplicial.νStrictGpds &T
        completeνStrictGpdsDiagram P = promoteνGpdsDiagram Q})
        Covers.SetsCover1Types :=
      completeIndexedDiagramCoverEquiv SimplicialLayer.arity strictEquiv weakEquiv.

    Definition Presents := indexedPresentation SimplicialLayer.arity strictEquiv weakEquiv.

    Definition completePresented :=
      completeIndexedPresentation SimplicialLayer.arity strictEquiv weakEquiv.

    Definition presentationsCoverEquiv:
      Equiv (forall Q: νGpdSimplicial.νGpds,
        merely {P: νStrictGpdSimplicial.νStrictGpds &T Presents P Q})
        Covers.SetsCover1Types :=
      indexedPresentationCoverEquiv SimplicialLayer.arity strictEquiv weakEquiv.
  End Simplicial.

  Module Cubical.
    Local Abbreviation strictEquiv :=
      StrictGpd.ReedyCorrespondence.ReedyCorrespondenceCubical.νStrictGpdsEquivMatchingSeq.
    Local Abbreviation weakEquiv :=
      ReedyEquiv.Gpd.ReedyCorrespondence.ReedyCorrespondenceCubical.νGpdsEquivMatchingSeq.

    Definition completeνStrictGpds
      (P: νStrictGpdCubical.νStrictGpds): νGpdCubical.νGpds :=
      Reedy.completeMatchingSeqIn CubicalLayer.arity
        (compEquiv weakEquiv (matchingSeqEquivPseudofunctor CubicalLayer.arity))
        (strictEquiv P).

    Definition completeνStrictGpdsDiagram@{v +} (P: νStrictGpdCubical.νStrictGpds):
      Pseudofunctor (locallyDiscrete (Op (νSemiShape CubicalLayer.arity)))
        HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
      completeIndexedDiagram CubicalLayer.arity strictEquiv P.

    Definition promoteνGpdsDiagram@{v +} (Q: νGpdCubical.νGpds):
      Pseudofunctor (locallyDiscrete (Op (νSemiShape CubicalLayer.arity)))
        HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
      promoteIndexedDiagram CubicalLayer.arity weakEquiv Q.

    Lemma completeνStrictGpdsDiagramSpec (P: νStrictGpdCubical.νStrictGpds):
      matchingSeqEquivPseudofunctor CubicalLayer.arity (weakEquiv (completeνStrictGpds P))
      = completeνStrictGpdsDiagram P.
    Proof.
      now apply (secEq (compEquiv weakEquiv (matchingSeqEquivPseudofunctor CubicalLayer.arity))).
    Defined.

    Definition completeνStrictGpdsSurjectiveCoverEquiv:
      Equiv (forall Q: νGpdCubical.νGpds, merely {P: νStrictGpdCubical.νStrictGpds &T
        completeνStrictGpdsDiagram P = promoteνGpdsDiagram Q})
        Covers.SetsCover1Types :=
      completeIndexedDiagramCoverEquiv CubicalLayer.arity strictEquiv weakEquiv.

    Definition Presents := indexedPresentation CubicalLayer.arity strictEquiv weakEquiv.

    Definition completePresented :=
      completeIndexedPresentation CubicalLayer.arity strictEquiv weakEquiv.

    Definition presentationsCoverEquiv:
      Equiv (forall Q: νGpdCubical.νGpds,
        merely {P: νStrictGpdCubical.νStrictGpds &T Presents P Q})
        Covers.SetsCover1Types :=
      indexedPresentationCoverEquiv CubicalLayer.arity strictEquiv weakEquiv.
  End Cubical.
End IndexedStrictification.
