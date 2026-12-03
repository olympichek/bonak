(** Strictification of groupoid diagrams on the semi-shape category. A set
    cover of all levels gives a strict diagram whose completion is the given
    weak diagram. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics HSet SigT Equiv Truncation Nat.
From Bonak.Lib Require Import HGpd.
From Bonak.Category Require Import Category.
From Bonak.Presheaf Require Import νSemiShape.
From Bonak.Presheaf.Strictification Require Import ChartDiagram
  DiagramCompletion DiagramCompletionUnit DiagramEvaluation.
From Bonak.Category.Groupoid Require Import Path Strict WeakEquivalence.
From Bonak.Category.Bicategory Require Import HGpdBicat LocallyDiscrete Pseudofunctor
  LocallyDiscretePseudofunctor PathDiagram PathDiagramUniverse HGpdDiagramEq.
Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Module PresheafStrictification (Tr: PropositionalTruncation)
  (Complete: CompletionDiagramsSig Tr).
  Import Tr.
  Module Covers := GroupoidSetCovers Tr.
  Module TF := Covers.W.TF.
  Module Coverage := ChartDiagram.ChartCoverage Tr.
  Module Comparison := CompletionComparisonsOn Tr Complete.
  Module Descent := Comparison.K.K.

  (** A chart can complete into a larger universe than the given diagram.
      Promotion leaves every object carrier unchanged and expresses the
      comparison in the universe of the completion. *)
  Definition promoteDiagram@{u v + | u <= v +} {arity: HSet}
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ u _ _ _ _ _ _ _}):
    Pseudofunctor (locallyDiscrete (Op (νSemiShape arity)))
      HGpdBicat@{_ _ _ v _ _ _ _ _ _ _} :=
    promotePseudofunctor Q.

  Definition totalDiagramCells {arity: HSet}
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat): HGpd :=
    gsigT (A := hgpdOfHSet {| Dom := nat; UIP := @natUIP |})
      (fun n => Q.(psObj) n).

  Definition strictDiagramOfCover {arity: HSet}
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat)
    (cover: Covers.SetCover (totalDiagramCells Q)):
    Functor (Op (νSemiShape arity)) StrictGroupoidCat :=
    chartDiagram (contractPseudofunctor Q)
      cover.1 (fun s => (cover.2.1 s).1) (fun s => (cover.2.1 s).2).

  (** An evaluation presents a weak diagram if its components are fully
      faithful and essentially surjective. Both diagrams retain their given
      carrier universes. *)
  Definition Presents {arity: HSet}
    (F: Functor (Op (νSemiShape arity)) StrictGroupoidCat)
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat): Type :=
    {E: DiagramEvaluation F (contractPseudofunctor Q) &T
      forall n, Covers.W.IsWeakEquivalence (E.(evalFunctor) n)}.

  Definition presentationOfCover {arity: HSet}
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat)
    (cover: Covers.SetCover (totalDiagramCells Q)):
    Presents (strictDiagramOfCover Q cover) Q :=
    (chartDiagramEvaluation (contractPseudofunctor Q)
      cover.1 (fun s => (cover.2.1 s).1) (fun s => (cover.2.1 s).2);
     Coverage.chartEvaluationWeak (contractPseudofunctor Q)
      cover.1 (fun s => (cover.2.1 s).1) (fun s => (cover.2.1 s).2) cover.2.2).

  Definition presentationsCoverEquiv (arity: HSet):
    Equiv (forall Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat,
      merely {F: Functor (Op (νSemiShape arity)) StrictGroupoidCat &T Presents F Q})
      Covers.SetsCover1Types.
  Proof.
    simple refine (qinvEquiv _ _ _ _).
    - intros present X. refine (TF.trMap _
        (present (constantPseudofunctor (Op (νSemiShape arity)) X))).
      intros [F [E w]]. exact (Covers.weakEquivalenceCover (pathGpd X)
        (E.(evalFunctor) 0) (w 0)).
    - intros covers Q. refine (TF.trMap _ (covers (totalDiagramCells Q))).
      intro c. exact (strictDiagramOfCover Q c; presentationOfCover Q c).
    - intro. now apply (piHProp (fun _ => merelyProp _)).
    - intro. now apply (piHProp (fun _ => merelyProp _)).
  Defined.

  Definition strictDiagramOfCoverEq {arity: HSet}
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat)
    (cover: Covers.SetCover (totalDiagramCells Q)):
    Complete.completeDiagram (strictDiagramOfCover Q cover) = promoteDiagram Q.
  Proof.
    pose (F := strictDiagramOfCover Q cover).
    pose (Y := contractPseudofunctor (Complete.completeDiagram F)).
    pose (X := contractPseudofunctor Q).
    pose (E := Comparison.E.completionEvaluation F).
    pose (chart := presentationOfCover Q cover).
    pose (D := chart.1).
    pose (wE := Comparison.E.completionEvaluationWeak F).
    pose (wD := chart.2).
    refine (eq_sym (secEq (locallyDiscretePseudofunctorEquiv _)
      (Complete.completeDiagram F)) • _).
    apply (hgpdPseudofunctorEq
      (promoteTargetTransformation Y.(pfStr) X.(pfStr)
        (fun i => (Descent.comparisonFunctor E D wE i).(fobj))
        (fun i j f => (Descent.comparisonNaturality E D wE f).(ncomp))
        (Descent.comparisonUnitLaw E D wE)
        (fun i j k f g x => Descent.comparisonCompLaw E D wE f g x))).
    intro i.
    pose (e := Descent.U.comparisonObjectEquiv
      (E.(evalFunctor) i) (wE i) (D.(evalFunctor) i) (wD i)).
    unshelve econstructor.
    - now exact (invEq e).
    - now exact (invEq e).
    - now exact (retEq e).
    - intro x. now exact (secEq e x).
  Defined.

  Definition completeDiagramSurjective (covers: Covers.SetsCover1Types)
    {arity: HSet}
    (Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat):
    merely {F: Functor (Op (νSemiShape arity)) StrictGroupoidCat &T
      Complete.completeDiagram F = promoteDiagram Q} :=
    TF.trMap
      (fun cover => (strictDiagramOfCover Q cover; strictDiagramOfCoverEq Q cover))
      (covers (totalDiagramCells Q)).

  (** The objects of a strict level and its completion unit cover the
      corresponding completed level. *)
  Definition completedDiagramLevelCover {arity: HSet}
    (F: Functor (Op (νSemiShape arity)) StrictGroupoidCat) n:
    Covers.SetCover ((Complete.completeDiagram F).(psObj) n).
  Proof.
    rewrite Complete.completeDiagramObj.
    now exact (Covers.weakEquivalenceCover
      (Complete.P.completedPaths (F.(fobj) n))
      (Complete.P.pathCompletionUnit (F.(fobj) n))
      (Complete.P.pathCompletionUnitWeak (F.(fobj) n))).
  Defined.

  (** Strictification of constant presheaves already implies the covering
      principle for all 1-types. Any fixed arity suffices. *)
  Definition completeDiagramSurjectiveCovers {arity: HSet}
    (surjective: forall Q: Pseudofunctor
      (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat,
      merely {F: Functor (Op (νSemiShape arity)) StrictGroupoidCat &T
        Complete.completeDiagram F = promoteDiagram Q}):
    Covers.SetsCover1Types.
  Proof.
    intro X. refine (TF.trMap _
      (surjective (constantPseudofunctor (Op (νSemiShape arity)) X))).
    intros [F e].
    pose (cover := rew [fun Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat =>
      Covers.SetCover (Q.(psObj) 0)] e in completedDiagramLevelCover F 0).
    (* The promoted level has the original carrier. Its fiber paths
       descend to the original path universe by equality induction. *)
    exists cover.1, cover.2.1. intro y.
    refine (TF.trMap _ (cover.2.2 y)).
    intros [x p]. exists x. now destruct p.
  Defined.

  Definition completeDiagramSurjectiveCoverEquiv (arity: HSet):
    Equiv (forall Q: Pseudofunctor (locallyDiscrete (Op (νSemiShape arity))) HGpdBicat,
      merely {F: Functor (Op (νSemiShape arity)) StrictGroupoidCat &T
        Complete.completeDiagram F = promoteDiagram Q})
      Covers.SetsCover1Types.
  Proof.
    simple refine (qinvEquiv _ _ _ _).
    - intros surjective X. now exact (completeDiagramSurjectiveCovers surjective X).
    - intros covers Q. now exact (completeDiagramSurjective covers Q).
    - intro. now apply (piHProp (fun Q => merelyProp _)).
    - intro. now apply (piHProp (fun X => merelyProp _)).
  Defined.
End PresheafStrictification.
