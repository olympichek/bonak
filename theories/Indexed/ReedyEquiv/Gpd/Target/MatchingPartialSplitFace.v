(** Faces of the partial matching split equivalence and their coherence: the
    split commutes with the face maps of the partial matching presentation and
    of the matching-step presentation. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics.
From Bonak.Lib Require Import HSet HGpd SigT Equiv Notation RewLemmas
  FinitePrefix LeSProp PathSquares.
From Bonak.Category Require Import Category.
From Bonak.Category.Bicategory Require Import PathDiagramLemmas.
From Bonak.Presheaf Require Import νSemiShape WordTensor.
From Bonak.Presentation.Gpd Require Import Presentation.
From Bonak.Presentation.PresheafEquiv.Gpd Require Import Pseudofunctor.
From Bonak.Indexed.ReedyEquiv.Gpd Require Import Cone.
From Bonak.Reedy.Gpd Require Import Reedy PathAlgebra Matching Shift Pullback.
From Bonak.Indexed.ReedyEquiv.Gpd.Target Require Import ShiftedPrefix
  PullbackReindex MatchingSplit MatchingPartialSplit.

Set Primitive Projections.
Set Printing Projections.
Import FinitePrefix WordTensor.

(** Naturality of the top face of a shifted matching object after flattening
    the residual map. *)
Set Keyed Unification.

Lemma paddedTopResidual {A: HSet} (p: nat) {k l: nat}
  (u: Word A k l) (a: A):
  compNatTrans (whiskerLNat (shiftFunctor A p) (residualNat (S p) u)) (paddedTopNat p k a) =
    compNatTrans (paddedTopNat p l a) (residualNat p u).
Proof.
  apply natTransEq; intro i.
  now exact (eq_sym ((residualNat (S p) u).(nnat)
    (a := raiseIndex i) (b := Some i) (topFaceWord i a))).
Defined.

Section ResidualTopFace.
Context {A: HSet} (p: nat) (F: PathDiagramFamily (Op (νSemiShape A)))
  {k l: nat} (u: Word A k l) (a: A).
Local Abbreviation Gamma := (residualMap (S p) F u).
Local Abbreviation shiftedResidual := (whiskerLNat (shiftFunctor A p) (residualNat (S p) u)).
Local Abbreviation oldShift := (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) l)).
Local Abbreviation newShift := (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) k)).

Local Definition FlatMatching: Type := MatchingObject (shiftedPrefix p k F).
Local Definition FlatValue (i: Index p): Type := cells (shiftedPrefix p k F) i.
Local Definition readFlatValue i g (z: FlatMatching): FlatValue i :=
  matchingValue z i g.

Local Lemma flatPathExt {x y: FlatMatching} (h k0: x = y)
  (values: forall i g,
    @f_equal FlatMatching (FlatValue i) (readFlatValue i g) x y h =
    @f_equal FlatMatching (FlatValue i) (readFlatValue i g) x y k0):
  h = k0.
Proof.
  now exact_no_check (matchingPathExt (shiftedPrefix p k F) h k0 values).
Defined.

Local Definition mappedTop
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F))): FlatMatching.
Proof.
  now exact_no_check (topFaceMatching (shiftedPrefix (S p) k F) a
    (mapMatching (shiftMap Gamma) b)).
Defined.

Local Polymorphic Definition pathStart {T: Type} {x y: T} (_: x = y): T := x.
Local Polymorphic Definition pathEnd {T: Type} {x y: T} (_: x = y): T := y.

Local Definition lowerTop
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F))):
  MatchingObject (shiftedPrefix p l F) :=
  pathStart (@shiftPrefixTopFace A p l F a b).

Local Definition lowerFlatten
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F))) :=
  @topFaceFlatten A p l F a b.

Local Definition lowerFlat b: MatchingObject (shiftedPrefix p l F) :=
  pathEnd (lowerFlatten b).

Local Definition residualAction: MatchingObject (shiftedPrefix p l F) -> FlatMatching :=
  residualMatching p F u.

Local Definition residualFlatTop b: FlatMatching := residualAction (lowerFlat b).

Local Definition rawTruncation
  (x: MatchingObject (shiftedPrefix p l F)) := truncatedResidualComparison p F u x.

Local Definition truncatedMatchingStart (x: MatchingObject (shiftedPrefix p l F)): FlatMatching.
Proof.
  let h := constr:(rawTruncation x) in
  lazymatch type of h with
  | @eq ?M ?b ?c => now exact_no_check (@pathStart M b c h)
  end.
Defined.

Local Definition truncatedMatchingEnd (x: MatchingObject (shiftedPrefix p l F)): FlatMatching.
Proof.
  let h := constr:(rawTruncation x) in
  lazymatch type of h with
  | @eq ?M ?b ?c => now exact_no_check (@pathEnd M b c h)
  end.
Defined.

Local Definition truncatedMatchingPath x : truncatedMatchingStart x = truncatedMatchingEnd x.
Proof. now exact_no_check (rawTruncation x). Defined.

Local Lemma truncatedMatchingPathValue x i g :
  let f := readFlatValue i g in
  @eq (@eq (FlatValue i) (f (truncatedMatchingStart x)) (f (truncatedMatchingEnd x)))
    (f_equal f (truncatedMatchingPath x))
    ltac:(now exact_no_check (eq_refl (f (truncatedMatchingStart x)))).
Proof.
  now exact_no_check (truncatedResidualComparisonValue p F u x i g).
Defined.

Local Definition mappedTruncatedTop b: FlatMatching := truncatedMatchingStart (lowerTop b).
Local Definition residualTop b: FlatMatching := truncatedMatchingEnd (lowerTop b).

Local Definition topMapPath b : mappedTop b = mappedTruncatedTop b.
Proof. now exact_no_check (topFaceMapNatural Gamma a b). Defined.

Local Definition truncatedTopPath b : mappedTruncatedTop b = residualTop b :=
  truncatedMatchingPath (lowerTop b).

Definition residualTopFaceMapNatural b : mappedTop b = residualTop b :=
  topMapPath b • truncatedTopPath b.

Local Definition residualFlattenPath b : residualTop b = residualFlatTop b.
Proof.
  let edge := constr:(lowerFlatten b) in
  lazymatch type of edge with
  | @eq ?M ?x ?y =>
      now exact_no_check (@f_equal M FlatMatching
        ltac:(now exact_no_check residualAction) x y edge)
  end.
Defined.

Local Definition flattenViaResidual b : mappedTop b = residualFlatTop b :=
  residualTopFaceMapNatural b • residualFlattenPath b.

Local Abbreviation flatNew := (matchingAction p (Op (νSemiShape A)) F newShift
  (shiftPrefixFunctor A p k) (paddedTopNat p k a)).
Local Abbreviation shiftOld b :=
  (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) l) F b).
Local Abbreviation shiftNew b :=
  (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) k) F b).

Local Definition flatMappedTop
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F))): FlatMatching.
Proof. now exact_no_check (flatNew (shiftNew (mapMatching (shiftMap Gamma) b))). Defined.

Local Definition flatTopMap
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F))): FlatMatching.
Proof.
  now exact_no_check (flatNew (matchingAction p (Op (νSemiShape A)) F
    oldShift newShift shiftedResidual (shiftOld b))).
Defined.

Local Definition mappedTopFlattenPath b : mappedTop b = flatMappedTop b.
Proof. now exact_no_check (topFaceFlatten p k F a (mapMatching (shiftMap Gamma) b)). Defined.

Local Definition flattenedTopMapPath b : flatMappedTop b = flatTopMap b.
Proof.
  unfold flatMappedTop, flatTopMap.
  refine (@f_equal (MatchingObject (pullbackDiagram newShift F))
    FlatMatching flatNew (shiftNew (mapMatching (shiftMap Gamma) b))
    (matchingAction p (Op (νSemiShape A)) F oldShift newShift shiftedResidual (shiftOld b)) _).
  now exact_no_check (matchingCompositeNatural (shiftFunctor A p)
    (shiftPrefixFunctor A (S p) l) (shiftPrefixFunctor A (S p) k) F
    (residualNat (S p) u) b).
Defined.

Local Definition flattenSquarePath b : flatTopMap b = residualFlatTop b.
Proof.
  now exact_no_check (diagramSquare
    (matchingPullbackDiagram (A := A) p (Op (νSemiShape A)) F)
    shiftedResidual (paddedTopNat p k a) (paddedTopNat p l a) (residualNat p u)
    (paddedTopResidual p u a) (shiftOld b)).
Defined.

Local Definition flattenViaTopFace b : mappedTop b = residualFlatTop b :=
  mappedTopFlattenPath b • (flattenedTopMapPath b • flattenSquarePath b).

Local Polymorphic Lemma compareMappedTriples {M V: Type} (f: M -> V)
  {x x1 x2 y1 y2 y: M} (lp: x = x1) (lq: x1 = x2) (lr: x2 = y)
  (rp: x = y1) (rq: y1 = y2) (rr: y2 = y)
  (h: (f_equal f lp • f_equal f lq) • f_equal f lr =
    f_equal f rp • (f_equal f rq • f_equal f rr)):
  f_equal f ((lp • lq) • lr) = f_equal f (rp • (rq • rr)).
Proof.
  now rewrite 4 eq_trans_map_distr.
Defined.

Local Polymorphic Lemma removeTwoLeftUnits {V: Type} {x y: V}
  (h j: x = x) (r: x = y) (Hh: h = eq_refl) (Hj: j = eq_refl):
  h • (j • r) = eq_refl • r.
Proof.
  now destruct (eq_sym Hh), (eq_sym Hj), r.
Defined.

Local Definition flatScalarLeft b i g :
  readFlatValue i g (mappedTop b) = readFlatValue i g (residualFlatTop b) :=
  (f_equal (readFlatValue i g) (topMapPath b)
    • f_equal (readFlatValue i g) (truncatedTopPath b))
    • f_equal (readFlatValue i g) (residualFlattenPath b).

Local Definition flatScalarRight b i g :
  readFlatValue i g (mappedTop b) = readFlatValue i g (residualFlatTop b) :=
  f_equal (readFlatValue i g) (mappedTopFlattenPath b)
    • (f_equal (readFlatValue i g) (flattenedTopMapPath b)
      • f_equal (readFlatValue i g) (flattenSquarePath b)).

Local Definition scalarTop b i g :
  readFlatValue i g (mappedTop b) = readFlatValue i g (residualFlatTop b).
Proof.
  now exact_no_check (eq_sym (Gamma.(mapNatural) (i := Some i) (j := raiseIndex i)
    (topFaceWord i a) (matchingValue b i g))).
Defined.

Local Definition scalarSquare b i g :
  readFlatValue i g (mappedTop b) = readFlatValue i g (residualFlatTop b).
Proof.
  now exact_no_check (f_equal (readFlatValue i g) (flattenSquarePath b)).
Defined.

Local Lemma topMapPathValue b i g :
  let f := readFlatValue i g in
  @eq (@eq (FlatValue i) (f (mappedTop b)) (f (mappedTruncatedTop b)))
    (f_equal f (topMapPath b)) ltac:(now exact_no_check (scalarTop b i g)).
Proof.
  let edge := eval unfold topMapPath, topFaceMapNatural in (topMapPath b) in
  lazymatch edge with
  | @matchingHomotopy ?A ?n ?X ?start ?finish ?values ?squares =>
      now exact_no_check (@matchingHomotopyValue A n X start finish values squares i g)
  end.
Defined.

Local Lemma truncatedTopPathValue b i g :
  let f := readFlatValue i g in
  @eq (@eq (FlatValue i) (f (mappedTruncatedTop b)) (f (residualTop b)))
    (f_equal f (truncatedTopPath b))
    ltac:(now exact_no_check (eq_refl (f (mappedTruncatedTop b)))).
Proof. now exact (truncatedMatchingPathValue (lowerTop b) i g).
Defined.

Local Definition lowerReadValue (i: Index p) (g: Word A (rank i) p)
  (z: MatchingObject (shiftedPrefix p l F)) := matchingValue z i g.

Local Lemma readResidualMapPath (i: Index p) (g: Word A (rank i) p)
  {x y: MatchingObject (shiftedPrefix p l F)} (e: x = y)
  (q: lowerReadValue i g x = lowerReadValue i g y)
  (h: f_equal (lowerReadValue i g) e = q):
  f_equal (readFlatValue i g) (f_equal residualAction e) =
    f_equal ((pathData _ _ F.(pfStr)).(phom) (residualWord (rank i) u)) q.
Proof. destruct h. now destruct e. Defined.

Local Lemma residualFlattenPathValue b i g :
  let f := readFlatValue i g in
  @eq (@eq (FlatValue i) (f (residualTop b)) (f (residualFlatTop b)))
    (f_equal f (residualFlattenPath b))
    ltac:(now exact_no_check (eq_refl (f (residualTop b)))).
Proof.
  cbn zeta. unfold residualFlattenPath.
  pose proof (topFaceFlattenValue p l F a b i g) as flatValue.
  lazymatch goal with
  | |- @eq _ (@f_equal _ _ _ _ _ (@f_equal _ _ _ ?low ?high ?edge)) _ =>
    lazymatch type of flatValue with
    | @eq _ _ ?unitPath =>
      now exact_no_check (@readResidualMapPath i g
        ltac:(now exact_no_check low) ltac:(now exact_no_check high)
        ltac:(now exact_no_check edge) ltac:(now exact_no_check unitPath)
        ltac:(now exact_no_check flatValue))
    end
  end.
Defined.

Local Opaque topMapPathValue truncatedTopPathValue residualFlattenPathValue.

Local Polymorphic Lemma mappedTripleCongruence {V: Type} {x y z w: V}
  {e e': x = y} {q q': y = z} {r r': z = w}
  (hp: e = e') (hq: q = q') (hr: r = r'):
  (e • q) • r = (e' • q') • r'.
Proof. now destruct hp, hq, hr. Defined.

Local Definition flatScalarNormalizeLeft
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F)))
  (i: Index p) (g: Word A (rank i) p) :=
  ltac:(pose proof (topMapPathValue b i g) as topValue;
  pose proof (truncatedTopPathValue b i g) as truncatedValue;
  pose proof (residualFlattenPathValue b i g) as residualValue;
  cbn zeta in topValue, truncatedValue, residualValue;
  lazymatch type of topValue with
  | @eq (@eq ?V ?x ?y) ?p ?p' =>
    lazymatch type of truncatedValue with
    | @eq (@eq ?Vq ?yq ?z) ?q ?q' =>
      lazymatch type of residualValue with
      | @eq (@eq ?Vr ?zr ?w) ?r ?r' =>
        constr_eq V Vq; constr_eq V Vr; constr_eq y yq; constr_eq z zr;
        exact (@mappedTripleCongruence V x y z w
          ltac:(now exact_no_check p) ltac:(now exact_no_check p')
          ltac:(now exact_no_check q) ltac:(now exact_no_check q')
          ltac:(now exact_no_check r) ltac:(now exact_no_check r')
          ltac:(now exact_no_check topValue) ltac:(now exact_no_check truncatedValue)
          ltac:(now exact_no_check residualValue))
      end
    end
  end).

Local Transparent topMapPathValue truncatedTopPathValue residualFlattenPathValue.

Local Definition mappedTopFlattenPathValue
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F)))
  (i: Index p) (g: Word A (rank i) p) :=
  ltac:(
    let edge := eval unfold mappedTopFlattenPath in (mappedTopFlattenPath b) in
    lazymatch edge with
    | @topFaceFlatten ?A ?p ?k ?F ?a ?m =>
        exact (@topFaceFlattenValue A p k F a m i g)
    end).

Local Definition flattenedTopMapPathValue
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F)))
  (i: Index p) (g: Word A (rank i) p) :=
  ltac:(
    let edge := eval unfold flattenedTopMapPath in (flattenedTopMapPath b) in
    lazymatch edge with
    | @f_equal _ _ (@matchingAction ?A ?p ?C ?F ?U ?V ?alpha) ?x ?y ?e =>
      pose proof (@matchingActionMapPath A p C F U V alpha x y e i g) as mappedValue;
      lazymatch e with
      | @matchingCompositeNatural ?A' ?p' ?q ?C' ?U' ?V' ?W' ?F' ?alpha' ?m =>
        pose proof (@matchingCompositeNaturalValue A' p' q C' U' V' W' F' alpha' m i g)
          as flatValue;
        rewrite flatValue in mappedValue;
        cbn [f_equal] in mappedValue;
        exact mappedValue
      end
    end).

Local Definition flattenCubeReadout
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F)))
  (i: Index p) (g: Word A (rank i) p) :=
  ltac:(
    let edge := eval unfold flattenSquarePath in (flattenSquarePath b) in
    lazymatch edge with
    | @diagramSquare _ _ _ _ _ _ ?alpha ?beta ?alpha' ?beta' ?e ?m =>
      exact (@matchingRelationValue A p (Op (νSemiShape A)) F
        _ _ _ _ alpha beta alpha' beta' e m i g
        (eq_sym ((residualNat (S p) u).(nnat)
          (a := raiseIndex i) (b := Some i) (topFaceWord i a))))
    end).

Local Definition flatScalarNormalizeRight
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F)))
  (i: Index p) (g: Word A (rank i) p) :=
  ltac:(
    pose proof (mappedTopFlattenPathValue b i g) as topValue;
    pose proof (flattenedTopMapPathValue b i g) as mapValue;
    pose proof (flattenCubeReadout b i g) as cubeValue;
    lazymatch type of topValue with
    | @eq (@eq ?V ?x _) ?tp _ =>
      lazymatch type of mapValue with
      | @eq (@eq ?V' _ _) ?mp _ =>
        lazymatch type of cubeValue with
        | @eq (@eq ?V'' _ ?y) ?square _ =>
          unify V V'; unify V V'';
          exact (@removeTwoLeftUnits V x y
            ltac:(now exact_no_check tp) ltac:(now exact_no_check mp)
            ltac:(now exact_no_check square)
            ltac:(now exact_no_check topValue) ltac:(now exact_no_check mapValue))
        end
      end
    end).

Local Lemma scalarFlatSquare b i g :
  (scalarTop b i g • eq_refl) • eq_refl = eq_refl • scalarSquare b i g.
Proof.
  pose proof (flattenCubeReadout b i g) as cubeReadout.
  assert (finishUnit : forall (T: Type) (x y: T) (p0 q0: x = y),
    q0 = p0 -> (eq_sym (eq_sym p0) • eq_refl) • eq_refl = eq_refl • q0).
  { intros T x y p0 q0 h0. destruct h0. now destruct q0. }
  cbv beta iota zeta delta [diagramSquare diagramRelation pullbackNaturality]
    in cubeReadout.
  cbn [shiftedPrefix] in cubeReadout.
  cbn [whiskerLNat shiftFunctor paddedTopNat residualNat shiftPrefixFunctor
    ncomp fobj fhom] in cubeReadout.
  cbn [matchingValue matchingCompEquiv qinvEquiv eqvFun matchingComposite]
    in cubeReadout.
  cbv beta iota zeta delta [matchingValue matchingComposite projT1] in cubeReadout.
  cbv beta iota zeta delta [shiftedPrefix] in cubeReadout.
  lazymatch type of cubeReadout with
  | @eq (@eq ?C ?x ?y) ?square ?relation =>
      pose proof (finishUnit C x y relation square cubeReadout) as unitSquare
  end.
  now exact_no_check unitSquare.
Defined.

Local Opaque flatScalarNormalizeLeft flatScalarNormalizeRight scalarFlatSquare.

Lemma topFaceMapNaturalityFlatten
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) l F))):
  flattenViaResidual b = flattenViaTopFace b.
Proof.
  unfold flattenViaResidual, flattenViaTopFace, residualTopFaceMapNatural.
  apply flatPathExt; intros i g.
  lazymatch goal with
  | |- @eq _ (@f_equal ?M ?V ?f ?x ?y
      (@eq_trans _ _ ?b _ (@eq_trans _ _ ?a _ ?lp ?lq) ?lr))
    (@f_equal _ _ _ _ _ (@eq_trans _ _ ?c _ ?rp
      (@eq_trans _ _ ?d _ ?rq ?rr))) =>
      refine (@compareMappedTriples M V f x a b c d y lp lq lr rp rq rr _)
  end.
  pose proof (flatScalarNormalizeLeft b i g) as leftValue.
  pose proof (flatScalarNormalizeRight b i g) as rightValue.
  pose proof (scalarFlatSquare b i g) as squareValue.
  let normalizePath := ltac:(fun term =>
    eval cbv beta iota zeta delta [readFlatValue matchingValue UniversePolymorphic.matchingValue
      FlatMatching FlatValue mappedTop mappedTruncatedTop residualTop residualFlatTop
      lowerTop lowerFlat lowerFlatten pathStart pathEnd residualAction
      topMapPath truncatedTopPath residualFlattenPath
      rawTruncation truncatedMatchingStart truncatedMatchingEnd truncatedMatchingPath
      flatMappedTop flatTopMap mappedTopFlattenPath flattenedTopMapPath flattenSquarePath
      scalarTop scalarSquare shiftedPrefix shiftMap residualMap diagramSquare diagramRelation] in term) in
  let synchronize := ltac:(fun lhs rhs =>
    first [constr_eq lhs rhs | unify lhs rhs]) in
  let synchronizeScalar := ltac:(fun lhs rhs =>
    let l := eval cbv beta iota zeta delta [cells UniversePolymorphic.cells
      topFaceMatching topFaceDiagramMap mapMatching mapValues mapCell matchingAction
      residualMatching matchingCompEquiv qinvEquiv eqvFun matchingComposite
      projT1 projT2 truncateMap pullbackMap pullbackCell reindexMap] in lhs in
    let r := eval cbv beta iota zeta delta [cells UniversePolymorphic.cells
      topFaceMatching topFaceDiagramMap mapMatching mapValues mapCell matchingAction
      residualMatching matchingCompEquiv qinvEquiv eqvFun matchingComposite
      projT1 projT2 truncateMap pullbackMap pullbackCell reindexMap] in rhs in
    synchronize l r) in
  let rec synchronizePath lhs rhs :=
    first [constr_eq lhs rhs |
      lazymatch lhs with
      | @eq_trans ?V ?x ?y ?z ?e ?f =>
        lazymatch rhs with
        | @eq_trans ?U ?x' ?y' ?z' ?e' ?f' =>
          synchronize V U;
          synchronizeScalar x x'; synchronizeScalar y y'; synchronizeScalar z z';
          synchronizePath e e'; synchronizePath f f'
        end
      | @eq_refl ?V ?x =>
        lazymatch rhs with
        | @eq_refl ?U ?x' => synchronize V U; synchronizeScalar x x'
        end
      | @f_equal ?A ?V ?f _ _ ?e =>
        lazymatch rhs with
        | @f_equal ?B ?U ?g _ _ ?e' =>
          synchronize A B; synchronize V U;
          synchronize f g; synchronize e e'
        end
      | _ => synchronize lhs rhs
      end] in
  lazymatch goal with
  | |- @eq ?P ?lhs ?rhs =>
    lazymatch type of leftValue with
    | @eq ?PL ?left ?leftNormal =>
      lazymatch type of squareValue with
      | @eq ?PS ?squareLeft ?squareRight =>
        lazymatch type of rightValue with
        | @eq ?PR ?right ?rightNormal =>
          lazymatch P with
          | @eq ?V _ _ =>
            lazymatch PL with
            | @eq ?VL _ _ =>
              lazymatch PR with
              | @eq ?VR _ _ =>
                lazymatch PS with
                | @eq ?VS _ _ => synchronize V VL; synchronize V VR; synchronize V VS
                end
              end
            end
          end;
          let scopedL := normalizePath lhs in
          let verifiedL := normalizePath left in
          let scopedR := normalizePath rhs in
          let verifiedR := normalizePath right in
          let compressedL := normalizePath leftNormal in
          let compressedR := normalizePath rightNormal in
          let cubeL := normalizePath squareLeft in
          let cubeR := normalizePath squareRight in
          synchronizePath scopedL verifiedL; synchronizePath scopedR verifiedR;
          synchronizePath compressedL cubeL; synchronizePath cubeR compressedR;
          let l := constr:((ltac:(now exact_no_check leftNormal)) : P) in
          let r := constr:((ltac:(now exact_no_check rightNormal)) : P) in
          now exact_no_check (@eq_trans P lhs l rhs
            ltac:(now exact_no_check leftValue)
            (@eq_trans P l r rhs
              ltac:(now exact_no_check squareValue)
              (@eq_sym P rhs r ltac:(now exact_no_check rightValue))))
        end
      end
    end
  end.
Defined.

Local Transparent flatScalarNormalizeLeft flatScalarNormalizeRight scalarFlatSquare.
End ResidualTopFace.

(** The shifted matching bridge commutes with the normalized residual faces.
    *)

Local Lemma reverseRelationAlgebra {T: Type} {a b c d: T}
  (p: a = b) (q: b = c) (r: d = c):
  p • (q • eq_sym r) = eq_sym (r • (eq_sym q • eq_sym p)).
Proof. now destruct p, q, r. Defined.

Local Lemma factorCubeAlgebra {T: Type} {x0 x1 x2 x3 x4 x5 x6 x7 x8: T}
  (j: x0 = x1) (f0: x2 = x1) (u: x2 = x3) (f1: x3 = x4)
  (v: x1 = x4) (s: x3 = x5) (q: x5 = x6) (g: x6 = x7)
  (r: x4 = x7) (m: x0 = x8) (j0: x8 = x7)
  (natural: u • f1 = f0 • v)
  (cube: s • (q • g) = f1 • r)
  (flatten: m • j0 = j • (v • r)):
  (j • eq_sym f0) • ((u • s) • q) = m • (j0 • eq_sym g).
Proof.
  destruct j, f0, u, s, q, g, m, f1.
  cbn in natural, cube, flatten |- *.
  rewrite eq_trans_refl_l in natural, cube, flatten.
  rewrite <- natural, <- cube in flatten. cbn in flatten.
  now rewrite flatten.
Defined.

Local Lemma attachmentBridgeAlgebra {T: Type} {x0 x1 x2 x3 x4 x5 x6: T}
  (n: x0 = x1) (a: x1 = x2) (q: x2 = x3) (m: x0 = x4)
  (g: x4 = x3) (r: x4 = x5) (s: x5 = x6)
  (square: n • (a • q) = m • g):
  a • (q • ((eq_sym g • r) • s)) = eq_sym n • (m • (r • s)).
Proof.
  destruct n, a, q, m, r, s. cbn in square |- *.
  rewrite eq_trans_refl_l in square. now rewrite <- square.
Defined.

(** Paste the comparison of the two maps before comparing the images
    of the attachment path. The boundary equality fixes the maps and the
    universe instances of their application to paths. *)
Local Polymorphic Lemma attachmentThroughMap {S T: Type} {f: S -> T}
  {x0 x1 x2 z: T} {u v t: S}
  {n: x0 = x1} {a: x1 = x2} {q: x2 = f v} {m: x0 = f u}
  {g: u = v} {r: u = t} {e: f t = z} {w: x0 = z}
  (attachment: w = m • (f_equal f r • e)) (square: n • (a • q) = m • f_equal f g):
  a • (q • (f_equal f (eq_sym g • r) • e)) = eq_sym n • w.
Proof.
  rewrite attachment, eq_trans_map_distr, fEqualSym.
  now exact (attachmentBridgeAlgebra n a q m (f_equal f g) (f_equal f r) e square).
Defined.

Local Polymorphic Lemma comparisonPathPaste {S T: Type} {f g: S -> T}
  {h: forall x, f x = g x} {y: S} {w: T}
  {after: f y = w} {after': g y = w} (boundary: h y • after' = after)
  {x: S} (p: x = y) {z: T} (before: z = f x):
  before • (f_equal f p • after) =
    (before • h x) • (f_equal g p • after').
Proof.
  destruct p; cbn [f_equal]. rewrite 2 eq_trans_refl_l.
  rewrite <- boundary. now apply eq_sym, eqTransAssoc.
Defined.

Definition shiftPrefixResidualFace {A: HSet} (p k q: nat) (Hq: q <= k) (a: A):
  compNatTrans (whiskerLNat (shiftFunctor A p) (residualNat (S p) (wgen k q a)))
    (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _ (shiftPrefixFunctorEq (A := A) p k)) =
  compNatTrans (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _ (shiftPrefixFunctorEq (A := A) p (S k)))
    (residualNat p (wgen (S k) (S q) a)) :=
  shiftPrefixResidualNat p (wgen k q a)
    • f_equal (fun w => compNatTrans
        (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _ (shiftPrefixFunctorEq (A := A) p (S k)))
        (residualNat p w)) (residualOneGen k q Hq a).

Definition residualNatExchange {A: HSet} (p k q: nat) (Hq: q <= k) (a c: A):
  compNatTrans (residualNat p (wgen (S k) (S q) a)) (residualNat p (wgen k 0 c)) =
    compNatTrans (residualNat p (wgen (S k) 0 c)) (residualNat p (wgen k q a)) :=
  residualNatComp p (wgen k 0 c) (wgen (S k) (S q) a)
    • (f_equal (fun w => residualNat p w) (eq_sym (wgenExchange k q Hq 0 leR_O a c))
      • eq_sym (residualNatComp p (wgen k q a) (wgen (S k) 0 c))).

Section BridgeFace.
Context {A: HSet} (p: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation MD := (matchingPullbackDiagram (A := A) p (Op (νSemiShape A)) F).
Local Abbreviation Q := (MatchingPartialPresentation p F).
Local Abbreviation CS n := (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) n)).

Definition shiftPrefixBridgeFace k q (Hq: q <= k) a
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) (S k) F))):
  shiftPrefixBridge p k F (mapMatching (shiftMap (residualMap (S p) F (wgen k q a))) b) =
    Q.(GFace) (S k) (S q) (⇑ Hq) a (shiftPrefixBridge p (S k) F b) :=
  f_equal (matchingAction p (Op (νSemiShape A)) F (CS k) (shiftPrefixFunctor A p (S k))
      (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A)))
        (CS k) (shiftPrefixFunctor A p (S k)) (shiftPrefixFunctorEq (A := A) p k)))
    (matchingCompositeNatural (shiftFunctor A p)
      (shiftPrefixFunctor A (S p) (S k)) (shiftPrefixFunctor A (S p) k) F
      (residualNat (S p) (wgen k q a)) b)
  • diagramSquare MD (whiskerLNat (shiftFunctor A p) (residualNat (S p) (wgen k q a)))
      (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A)))
        (CS k) (shiftPrefixFunctor A p (S k)) (shiftPrefixFunctorEq (A := A) p k))
      (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A)))
        (CS (S k)) (shiftPrefixFunctor A p (S (S k)))
        (shiftPrefixFunctorEq (A := A) p (S k)))
      (residualNat p (wgen (S k) (S q) a)) (shiftPrefixResidualFace p k q Hq a)
      (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) (S k)) F b).

Definition matchingTopFactor k a (b: MatchingObject (pullbackDiagram (CS k) F)) :=
  diagramFactor MD (shiftPrefixFunctorEq (A := A) p k) (residualNat p (wgen k 0 a))
    (paddedTopNat p k a) (shiftTopNatComp p k a) b.

(** Give both sides of the factorization the same matching-object path type.
    The kernel checks the conversion from the diagram factor to that type. *)
Local Definition shiftedFactorPath k a
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) k F))):
  @eq (MatchingObject (shiftedPrefix p k F))
    (topFaceMatching (shiftedPrefix (S p) k F) a b)
    (residualMatching p F (wgen k 0 a) (shiftPrefixBridge p k F b)).
Proof.
  now exact_no_check (topFaceFlatten p k F a b
    • eq_sym (matchingTopFactor k a
        (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) k) F b))).
Defined.

Lemma shiftPrefixTopFaceFactor k a
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) k F))):
  @eq (@eq (MatchingObject (shiftedPrefix p k F))
    (topFaceMatching (shiftedPrefix (S p) k F) a b)
    (residualMatching p F (wgen k 0 a) (shiftPrefixBridge p k F b)))
    ltac:(now exact_no_check (shiftPrefixTopFace p k F a b))
    ltac:(now exact_no_check (shiftedFactorPath k a b)).
Proof. now exact_no_check (eq_refl (shiftPrefixTopFace p k F a b)). Defined.

Lemma matchingMixedReverse k q (Hq: q <= k) a c
  (b: Q.(G0) (S (S k))):
  diagramSquare MD (residualNat p (wgen (S k) (S q) a)) (residualNat p (wgen k 0 c))
    (residualNat p (wgen (S k) 0 c)) (residualNat p (wgen k q a))
    (residualNatExchange p k q Hq a c) b = eq_sym (Q.(GFaceCoh) k q Hq 0 leR_O a c b).
Proof.
  change (diagramRelation (pathData _ _ MD.(pfStr))
    (residualNat p (wgen (S k) (S q) a)) (residualNat p (wgen k 0 c))
    (residualNat p (wgen (S k) 0 c)) (residualNat p (wgen k q a))
    (residualNatExchange p k q Hq a c) b =
    eq_sym (diagramRelation (pathData _ _ (MatchingPartialDiagram p F).(pfStr))
      (wgen (S k) 0 c) (wgen k q a) (wgen (S k) (S q) a) (wgen k 0 c)
      (wgenExchange k q Hq 0 leR_O a c) b)).
  refine (_ • f_equal (@eq_sym _ _ _) (eq_sym
    (pullbackDiagramRelation (residualFunctor A p) MD
      (wgen (S k) 0 c) (wgen k q a) (wgen (S k) (S q) a) (wgen k 0 c)
      (wgenExchange k q Hq 0 leR_O a c) (eq_sym (residualNatExchange p k q Hq a c)) b))).
  unfold diagramRelation, phomEq. rewrite fEqualSym.
  now apply reverseRelationAlgebra.
Defined.

Local Definition bridgeRight (k q: nat) (a c: A)
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) (S k) F))) :=
  ltac:(let first := constr:(residualTopFaceMapNatural p F (wgen k q a) c b) in
    let top := constr:(@shiftPrefixTopFace A p (S k) F c b) in
    let ft := type of first in let tt := type of top in
    lazymatch ft with @eq ?target ?start ?joint' =>
      let joint := eval cbv beta delta [residualTop truncatedMatchingEnd rawTruncation
        lowerTop pathStart pathEnd] in joint' in
      lazymatch joint with ?act ?arg =>
        lazymatch tt with @eq ?dom ?source ?finish =>
          constr_eq arg source;
          let funty := type of act in
          lazymatch funty with ?sourceType -> ?targetType =>
            let target0 := eval cbv beta delta [FlatMatching] in target in
            constr_eq dom sourceType; constr_eq target0 targetType;
            let mapped := constr:(@f_equal dom target0 act source finish top) in
            exact (@eq_trans target0 start joint (act finish) first mapped)
          end
        end
      end
    end).

Local Definition topBridgeRoute k q (Hq: q <= k) a c
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) (S k) F))) :=
  shiftPrefixTopFace p k F c
      (mapMatching (shiftMap (residualMap (S p) F (wgen k q a))) b)
    • (f_equal (Q.(GFace) k 0 leR_O c) (shiftPrefixBridgeFace k q Hq a b)
      • eq_sym (Q.(GFaceCoh) k q Hq 0 leR_O a c (shiftPrefixBridge p (S k) F b))).
Local Polymorphic Definition compareFaceRoutes {T: Type} {x y: T} (l: x = y)
  {x' y': T} (r: x' = y') (hx: x = x') (hy: y = y'): Type.
Proof. destruct hx, hy. exact (l = r). Defined.

Local Definition faceFormula (k q: nat) (Hq: q <= k) (a c: A)
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) (S k) F))): Type :=
  ltac:(let l := constr:(topBridgeRoute k q Hq a c b) in
    let r := constr:(bridgeRight k q a c b) in
    let tl := type of l in let tr := type of r in
    lazymatch tl with @eq ?C ?x ?y =>
      lazymatch tr with @eq ?D ?x' ?y' =>
        constr_eq C D;
        let src := eval cbv beta delta [mappedTop] in x' in
        constr_eq x src;
        unify y y';
        exact (@compareFaceRoutes C x y l x' y' r (@eq_refl C x) (@eq_refl C y))
      end
    end).
Local Definition bridgeCoreComparison k q (Hq: q <= k) a c
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) (S k) F))) :=
  ltac:(
  pose proof (homotopyNat _ _ (matchingTopFactor k c)
        (matchingCompositeNatural (shiftFunctor A p)
          (shiftPrefixFunctor A (S p) (S k)) (shiftPrefixFunctor A (S p) k) F
          (residualNat (S p) (wgen k q a)) b)) as natural;
  pose proof (diagramIsoCube MD (shiftPrefixFunctorEq (A := A) p (S k)) (shiftPrefixFunctorEq (A := A) p k)
        (whiskerLNat (shiftFunctor A p) (residualNat (S p) (wgen k q a)))
        (residualNat p (wgen (S k) (S q) a)) (residualNat p (wgen k q a))
        (paddedTopNat p (S k) c) (paddedTopNat p k c)
        (residualNat p (wgen (S k) 0 c)) (residualNat p (wgen k 0 c))
        (shiftPrefixResidualFace p k q Hq a)
        (shiftTopNatComp p (S k) c) (shiftTopNatComp p k c)
        (paddedTopResidual p (wgen k q a) c) (residualNatExchange p k q Hq a c)
        (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) (S k)) F b)) as cube;
  pose proof (topFaceMapNaturalityFlatten p F (wgen k q a) c b) as flatten;
  unfold flattenViaResidual, flattenViaTopFace in flatten;
  lazymatch type of natural with
  | @eq (@eq ?T ?x2 ?x4) (@eq_trans _ _ ?x3 _ ?u ?f1) (@eq_trans _ _ ?x1 _ ?f0 ?v) =>
    lazymatch type of cube with
    | @eq (@eq ?U _ ?x7) (@eq_trans _ _ ?x5 _ ?s (@eq_trans _ _ ?x6 _ ?q ?g))
        (@eq_trans _ _ _ _ _ ?r) =>
      lazymatch type of flatten with
      | @eq (@eq ?V ?x0 _) (@eq_trans _ _ ?x8 _ ?m ?j0)
          (@eq_trans _ _ _ _ ?j _) =>
        first [constr_eq T U | idtac]; first [constr_eq T V | idtac];
        pose proof (@factorCubeAlgebra T
          ltac:(now exact_no_check x0) ltac:(now exact_no_check x1)
          ltac:(now exact_no_check x2) ltac:(now exact_no_check x3)
          ltac:(now exact_no_check x4) ltac:(now exact_no_check x5)
          ltac:(now exact_no_check x6) ltac:(now exact_no_check x7)
          ltac:(now exact_no_check x8)
          ltac:(now exact_no_check j) ltac:(now exact_no_check f0)
          ltac:(now exact_no_check u) ltac:(now exact_no_check f1)
          ltac:(now exact_no_check v) ltac:(now exact_no_check s)
          ltac:(now exact_no_check q) ltac:(now exact_no_check g)
          ltac:(now exact_no_check r) ltac:(now exact_no_check m)
          ltac:(now exact_no_check j0)
          ltac:(now exact_no_check natural) ltac:(now exact_no_check cube)
          ltac:(now exact_no_check flatten)) as factored
      end
    end
  end; exact factored).

Lemma shiftPrefixTopFaceFace k q (Hq: q <= k) a c
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) (S k) F))):
  faceFormula k q Hq a c b.
Proof.
  unfold faceFormula, compareFaceRoutes, topBridgeRoute, bridgeRight.
  pose proof (bridgeCoreComparison k q Hq a c b) as factored.
  lazymatch goal with
  | |- @eq _ (@eq_trans _ _ _ _ (@shiftPrefixTopFace _ _ _ _ _ ?mapped) _) _ =>
      pose proof (shiftPrefixTopFaceFactor k c mapped) as topFactor
  end.
  pose proof (matchingMixedReverse k q Hq a c (shiftPrefixBridge p (S k) F b)) as mixed.
  pose proof (shiftPrefixTopFaceFactor (S k) c b) as oldFactor.
  assert (mapFactor : forall (S T: Type) (f: S -> T) (x y z: S)
    (h: x = y) (l: x = z) (r: y = z), h = l • eq_sym r ->
    f_equal f h = f_equal f l • eq_sym (f_equal f r)).
  {
  intros S0 T0 f x y z h l r H.
  destruct (eq_sym H).
  rewrite eq_trans_map_distr.
  now rewrite fEqualSym.
  }
  unfold shiftedFactorPath in oldFactor.
  lazymatch goal with
  | |- @eq _ _ (@eq_trans _ _ _ _ _ (@f_equal ?S ?T ?f ?x ?y ?h)) =>
    lazymatch type of oldFactor with
    | @eq _ _ (@eq_trans _ _ ?z _ ?l (@eq_sym _ _ _ ?r)) =>
        pose proof (mapFactor S T f x y
          ltac:(now exact_no_check z) h
          ltac:(now exact_no_check l) ltac:(now exact_no_check r)
          ltac:(now exact_no_check oldFactor)) as rightFactor
    end
  end.
  assert (mapBridge : forall (S T U: Type) (f: T -> U) (g: S -> T) (x y: S)
    (z: T) (e: x = y) (h: g y = z),
    f_equal f (f_equal g e • h) = f_equal (fun t => f (g t)) e • f_equal f h).
  {
  intros S0 T0 U0 f g x y z e h.
  now rewrite eq_trans_map_distr, f_equal_compose.
  }
  lazymatch goal with
  | |- @eq _ (@eq_trans _ _ _ _ _ (@eq_trans _ _ _ _ (@f_equal ?T ?U ?f _ ?z ?bridge) _)) _ =>
    let body := eval unfold shiftPrefixBridgeFace in bridge in
    lazymatch body with
    | @eq_trans _ _ _ _ (@f_equal ?S _ ?g ?x ?y ?e) ?h =>
      pose proof (mapBridge S T U f g x y z e h) as bridgeFactor
    end
  end.
  assert (alignRoutes : forall (T: Type) (x y z w j: T)
    (l l': x = y) (m m': y = z) (n n': z = w)
    (r: x = j) (s s': j = w),
    l = l' -> m = m' -> n' = n -> s = s' ->
    l' • (m' • n') = r • s' -> l • (m • n) = r • s).
  {
  intros T0 x y z w j l0 l' m0 m' n0 n' r s s' hl hm hn hs core.
  destruct hl, hm, hn, hs.
  now exact core.
  }
  lazymatch goal with
  | |- @eq (@eq ?T ?x ?w)
      (@eq_trans _ _ ?y _ ?l (@eq_trans _ _ ?z _ ?m ?n))
      (@eq_trans _ _ ?j _ ?r ?s) =>
    lazymatch type of topFactor with
    | @eq _ _ ?l' =>
      lazymatch type of bridgeFactor with
      | @eq _ _ ?m' =>
        lazymatch type of mixed with
        | @eq _ ?n' _ =>
          lazymatch type of rightFactor with
          | @eq _ _ ?s' =>
            now exact_no_check (alignRoutes T
              ltac:(now exact_no_check x) ltac:(now exact_no_check y)
              ltac:(now exact_no_check z) ltac:(now exact_no_check w)
              ltac:(now exact_no_check j)
              ltac:(now exact_no_check l) ltac:(now exact_no_check l')
              ltac:(now exact_no_check m) ltac:(now exact_no_check m')
              ltac:(now exact_no_check n) ltac:(now exact_no_check n')
              ltac:(now exact_no_check r) ltac:(now exact_no_check s)
              ltac:(now exact_no_check s')
              ltac:(now exact_no_check topFactor) ltac:(now exact_no_check bridgeFactor)
              ltac:(now exact_no_check mixed) ltac:(now exact_no_check rightFactor)
              ltac:(now exact_no_check factored))
          end
        end
      end
    end
  end.
Defined.

Lemma residualMapBoundary k q (Hq: q <= k) a
  (t: (wholeCellDiagram p F).(pfObj) (S k)):
  truncatedResidualComparison p F (wgen k q a) (partialBoundary p F (S k) t)
    • boundaryNatural p F (wgen k q a) t =
  mapBoundary (residualMap (S p) F (wgen k q a)) t.
Proof.
  apply (matchingPathExt (shiftedPrefix p k F)); intros i g.
  lazymatch goal with
  | |- context [f_equal ?read (?first • ?second)] =>
      rewrite (eq_trans_map_distr read first second)
  end.
  rewrite (truncatedResidualComparisonValue p F (wgen k q a)
    (partialBoundary p F (S k) t) i g).
  pose proof (boundaryNaturalValue p F (wgen k q a) t i g) as hb.
  lazymatch goal with
  | |- @eq ?P ?lhsExpr (f_equal ?read (@mapBoundary ?AA ?nn ?XX ?YY ?DD ?tt)) =>
      pose proof (@mapBoundaryValue AA nn XX YY DD tt i g) as hmExact
  end.
  lazymatch goal with
  | |- @eq ?P ?lhsExpr ?rhsExpr =>
      lazymatch type of hb with
      | @eq _ _ ?common =>
          assert (hmGoal : @eq P rhsExpr common) by exact hmExact
      end
  end.
  assert (unitThroughCommon : forall (T: Type) (x y: T) (u v w: x = y),
    u = w -> v = w -> eq_refl • u = v).
  { intros T x y u v w hu hv. subst u v. now destruct w. }
  cbv beta iota zeta delta
    [matchingValue mapMatching mapValues projT1 residualMatching]
    in hb, hmExact, hmGoal |- *.
  cbv beta iota zeta delta [Reedy.UniversePolymorphic.matchingValue projT1 projT2]
    in hb, hmExact, hmGoal |- *.
  lazymatch goal with
  | |- @eq ?P (@eq_trans _ _ _ _ _ ?lhsPath) ?rhsPath =>
      lazymatch type of hmGoal with
      | @eq _ _ ?common =>
          assert (hbGoal : @eq P lhsPath common) by exact hb
      end
  end.
  lazymatch goal with
  | |- @eq (@eq ?C ?x ?y) (@eq_trans _ _ _ _ _ ?lhsPath) ?rhsPath =>
      lazymatch type of hbGoal with
      | @eq _ _ ?common =>
          now exact (unitThroughCommon C x y lhsPath rhsPath common hbGoal hmGoal)
      end
  end.
Defined.

(** Read the two residual maps from their boundary comparison, so that
    the attachment path uses the same universe instances. *)
Definition splitMapAttachmentResidual k q (Hq: q <= k) a
  (s: SplitMatching (shiftedPrefix (S p) (S k) F)) c :=
  comparisonPathPaste (residualMapBoundary k q Hq a (s.2 c).1) (s.2 c).2
    (topFaceMapNatural (residualMap (S p) F (wgen k q a)) c s.1).

(** Take the matching-object domains from the paths to be composed.
    Applying those paths then uses the same universe instances as their
    original declarations. *)
Local Definition splitAttachmentDomain (k q: nat) (Hq: q <= k) (a: A): Type :=
  ltac:(let f := type of (splitMapAttachmentResidual k q Hq a) in
    lazymatch f with forall s: ?D, _ => exact D end).

Local Definition splitAttachmentBase (k q: nat) (Hq: q <= k) (a: A)
  (s: splitAttachmentDomain k q Hq a) (c: A):
  ltac:(let f := type of (shiftPrefixTopFaceFace k q Hq a c) in
    lazymatch f with forall b: ?D, _ => exact D end) := s.1.

Definition matchingStepBridgeFaceSquare k q (Hq: q <= k) a
  (s: splitAttachmentDomain k q Hq a) c :=
  ltac:(pose proof (splitMapAttachmentResidual k q Hq a s c) as boundary;
    pose proof (shiftPrefixTopFaceFace k q Hq a c (splitAttachmentBase k q Hq a s c)) as square;
    cbv beta iota zeta delta [faceFormula compareFaceRoutes topBridgeRoute bridgeRight
      FlatMatching mappedTop mappedTruncatedTop residualTop truncatedMatchingStart
      truncatedMatchingEnd residualTopFaceMapNatural topMapPath truncatedTopPath
      truncatedMatchingPath rawTruncation lowerTop pathStart pathEnd
      splitAttachmentBase] in square;
    lazymatch type of boundary with
    | @eq _ ?attachment (@eq_trans ?B ?x0 _ ?z ?m
        (@eq_trans _ _ _ _ (@f_equal ?D ?C ?f ?u ?t ?r) ?e)) =>
      lazymatch type of square with
      | @eq _ (@eq_trans _ _ ?x1 _ ?n (@eq_trans _ _ ?x2 _ ?a0 ?q0))
          (@eq_trans ?B' _ _ _ ?m' (@f_equal ?D' ?C' ?f' ?u' ?v ?g)) =>
        constr_eq B B'; constr_eq D D'; constr_eq C C';
        constr_eq f f'; constr_eq u u'; constr_eq m m';
        let result := constr:(@attachmentThroughMap D B f x0 x1 x2 z u v t
          n a0 q0 m g r e attachment boundary square) in
        exact result
      end
    end).

Section BridgeReadout.
Context (k q: nat) (Hq: q <= k) (a: A)
  (s: SplitMatching (shiftedPrefix (S p) (S k) F)).
Local Abbreviation stepSource :=
  (matchingStepBridge p F k (splitMap (residualMap (S p) F (wgen k q a)) s)).
Local Abbreviation stepTarget :=
  (matchingStepFace p F k q Hq a (matchingStepBridge p F (S k) s)).
Local Abbreviation stepBase := (MatchingObject (shiftedPrefix p (S k) F)).
Local Abbreviation stepCell := ((F.(pfObj) (p + k)).(GDom)).
Local Abbreviation stepBoundary := (MatchingObject (shiftedPrefix p k F)).
Local Abbreviation stepFace c := (residualMatching p F (wgen k 0 c)).
Local Abbreviation stepPartial := (partialBoundary p F k).

Local Definition bridgeFaceBasePath : @eq stepBase stepSource.1 stepTarget.1.
Proof.
  cbn [matchingStepBridge matchingStepFace sigTEquiv sigTEquivFst sigTEquivSnd
    qinvEquiv eqvFun compEquiv splitMap projT1].
  now exact (shiftPrefixBridgeFace k q Hq a s.1).
Defined.

Local Definition bridgeFaceCellPath (c: A) :
  @eq stepCell (stepSource.2 c).1 (stepTarget.2 c).1.
Proof. now reflexivity. Defined.

Local Definition bridgeFaceAttachmentSquare :
  ltac:(let build := constr:(@attachmentEq A stepBase stepCell stepBoundary
    (fun c => stepFace c) stepPartial stepSource stepTarget) in
    lazymatch type of build with forall _ : ?P, _ =>
      let T := type of bridgeFaceBasePath in constr_eq T P
    end;
    let bindBase := constr:(build bridgeFaceBasePath) in
    lazymatch type of bindBase with forall _ : ?P, _ =>
      let T := type of bridgeFaceCellPath in constr_eq T P
    end;
    let rest := type of (bindBase bridgeFaceCellPath) in
    lazymatch rest with forall _ : ?S, _ => exact S end).
Proof.
  intro c. unfold bridgeFaceBasePath, bridgeFaceCellPath.
  pose proof (matchingStepBridgeFaceSquare k q Hq a) as squareAtSplit.
  lazymatch type of squareAtSplit with forall _ : ?T, _ =>
    let T0 := eval cbv beta iota zeta delta [splitAttachmentDomain] in T in
    let S := type of s in constr_eq S T0
  end.
  pose proof (squareAtSplit s c) as square.
  cbv beta iota zeta delta [matchingStepFace matchingStepBridge sigTEquiv
    sigTEquivFst sigTEquivSnd qinvEquiv eqvFun compEquiv
    Datatypes.projT1 Datatypes.projT2 MatchingPartialSplit.prependMatchingPath
    Funext.piEquiv] in square |- *.
  cbn [splitMap projT1 projT2] in square |- *.
  cbn [f_equal eq_trans] in square |- *.
  (* Compare the face and cell actions at their shifted-prefix expressions. *)
  repeat (lazymatch goal with
  | |- context [@GFace ?J ?D ?l ?r ?H ?d] =>
    let old := constr:(@GFace J D l r H d) in
    let fresh := constr:(residualMatching p F (wgen l r d)) in
    progress change old with fresh
  end).
  repeat (lazymatch type of square with
  | context [@GFace ?J ?D ?l ?r ?H ?d] =>
    let old := constr:(@GFace J D l r H d) in
    let fresh := constr:(residualMatching p F (wgen l r d)) in
    progress change old with fresh in square
  end).
  repeat (lazymatch goal with
  | |- context [(pathData _ _ (wholeCellDiagram p F).(pfStr)).(phom) ?u] =>
    let old := constr:((pathData _ _ (wholeCellDiagram p F).(pfStr)).(phom) u) in
    let fresh := constr:((pathData _ _ F.(pfStr)).(phom) (residualWord p u)) in
    progress change old with fresh
  end).
  repeat (lazymatch goal with
  | |- context [@G0 ?J ?D ?l] =>
    let old := constr:(@G0 J D l) in
    let fresh := constr:(MatchingObject (shiftedPrefix p l F)) in
    progress change old with fresh
  end).
  repeat (lazymatch type of square with
  | context [@G0 ?J ?D ?l] =>
    let old := constr:(@G0 J D l) in
    let fresh := constr:(MatchingObject (shiftedPrefix p l F)) in
    progress change old with fresh in square
  end).
  repeat (lazymatch goal with
  | |- context [(residualMap (S p) F (wgen k q a)).(mapCell) None ?t] =>
    let old := constr:((residualMap (S p) F (wgen k q a)).(mapCell) None t) in
    let fresh := constr:((pathData _ _ F.(pfStr)).(phom) (residualWord p (wgen k q a)) t) in
    progress change old with fresh
  end).
  cbv beta iota zeta delta [partialBoundary] in square |- *.
  repeat (lazymatch goal with
  | |- context [GDom (MatchingObject (baseDiagram (shiftedPrefix (S p) ?l F)))] =>
    let old := constr:(GDom (MatchingObject (baseDiagram (shiftedPrefix (S p) l F)))) in
    let fresh := constr:(GDom (MatchingObject (shiftedPrefix p l F))) in
    progress change old with fresh
  end).
  repeat (lazymatch goal with
  | |- context [GDom (MatchingObject (truncateDiagram (shiftedPrefix (S p) ?l F)))] =>
    let old := constr:(GDom (MatchingObject (truncateDiagram (shiftedPrefix (S p) l F)))) in
    let fresh := constr:(GDom (MatchingObject (shiftedPrefix p l F))) in
    progress change old with fresh
  end).
  (* Share the input projections before matching the two equations. *)
  set (sourceBase := s.1) in square |- *.
  set (sourceCell := (s.2 c).1) in square |- *.
  set (sourcePath := (s.2 c).2) in square |- *.
  repeat (lazymatch type of square with
  | context [@projT1 ?D ?P s] =>
    let old := constr:(@projT1 D P s) in progress change old with sourceBase in square
  end).
  repeat (lazymatch type of square with
  | context [@projT1 ?D ?P ((@projT2 ?B ?Q s) c)] =>
    let old := constr:(@projT1 D P ((@projT2 B Q s) c)) in
    progress change old with sourceCell in square
  end).
  repeat (lazymatch type of square with
  | context [@projT2 ?D ?P ((@projT2 ?B ?Q s) c)] =>
    let old := constr:(@projT2 D P ((@projT2 B Q s) c)) in
    progress change old with sourcePath in square
  end).
  repeat (lazymatch goal with
  | |- context [@projT1 ?D ?P s] =>
    let old := constr:(@projT1 D P s) in progress change old with sourceBase
  end).
  repeat (lazymatch goal with
  | |- context [@projT1 ?D ?P ((@projT2 ?B ?Q s) c)] =>
    let old := constr:(@projT1 D P ((@projT2 B Q s) c)) in
    progress change old with sourceCell
  end).
  repeat (lazymatch goal with
  | |- context [@projT2 ?D ?P ((@projT2 ?B ?Q s) c)] =>
    let old := constr:(@projT2 D P ((@projT2 B Q s) c)) in
    progress change old with sourcePath
  end).
  lazymatch type of square with @eq ?S ?a1 ?a2 =>
    lazymatch goal with |- @eq ?T ?b1 ?b2 =>
      constr_eq S T; constr_eq a1 b1; constr_eq a2 b2
    end
  end.
  now exact square.
Defined.

Definition matchingStepBridgeFace :=
  ltac:(let build := constr:(@attachmentEq A stepBase stepCell stepBoundary
    (fun c => stepFace c) stepPartial stepSource stepTarget) in
    lazymatch type of build with forall _ : ?P, _ =>
      let T := type of bridgeFaceBasePath in constr_eq T P
    end;
    let bindBase := constr:(build bridgeFaceBasePath) in
    lazymatch type of bindBase with forall _ : ?P, _ =>
      let T := type of bridgeFaceCellPath in constr_eq T P
    end;
    let bindCell := constr:(bindBase bridgeFaceCellPath) in
    lazymatch type of bindCell with forall _ : ?P, _ =>
      let T := type of bridgeFaceAttachmentSquare in constr_eq T P
    end;
    exact (bindCell bridgeFaceAttachmentSquare)).

Lemma matchingStepBridgeFaceBase:
  f_equal (fun z: MatchingStep p F k => z.1) matchingStepBridgeFace =
    shiftPrefixBridgeFace k q Hq a s.1.
Proof. now apply attachmentEqBase. Defined.

Lemma matchingStepBridgeFaceCell c:
  f_equal (fun z: MatchingStep p F k => (z.2 c).1) matchingStepBridgeFace = eq_refl.
Proof.
  now exact (@attachmentEqTop A stepBase stepCell stepBoundary (fun c => stepFace c) stepPartial
    stepSource stepTarget bridgeFaceBasePath bridgeFaceCellPath bridgeFaceAttachmentSquare c).
Defined.
End BridgeReadout.
End BridgeFace.

(** The base map of the partial matching split and its face coherence. *)

Section NormalizedBase.
Context {A: HSet} (p: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation MD := (matchingPullbackDiagram (A := A) p (Op (νSemiShape A)) F).
Local Abbreviation U := (shiftedResidualFunctor A p).
Local Abbreviation V := (residualFunctor A p).
Local Abbreviation alpha := (shiftPrefixResidualTransformation A p).
Local Abbreviation P := (MatchingPartialPresentation (S p) F).
Local Abbreviation D := (keptResidualPresentation p F).
Local Abbreviation Q := (MatchingPartialPresentation p F).
Local Abbreviation phi := (residualShiftCell MD U V alpha).
Local Abbreviation phiFace := (residualShiftFace MD U V alpha).

Definition splitBaseMap k (m: P.(G0) k): Q.(G0) (S k) :=
  (matchingPartialSplitEquiv p F k m).1.

Local Opaque matchingCompEquiv keepMatching mapMatching.

Definition splitBaseFace k q (Hq: q <= k) a (m: P.(G0) (S k)):
  splitBaseMap k (P.(GFace) k q Hq a m) =
    Q.(GFace) (S k) (S q) (⇑ Hq) a (splitBaseMap (S k) m) :=
  f_equal (phi k) (keptResidualFace p F k q Hq a m)
    • phiFace k q Hq a (keptResidualMap p F (S k) m).

Local Opaque keptResidualMap residualShiftCell keptResidualFace residualShiftFace.

Lemma splitBaseFaceCoh k q (Hq: q <= k) r (Hr: r <= q) a b
  (m: P.(G0) (S (S k))):
  (splitBaseFace k q Hq a (P.(GFace) (S k) r (Hr ↕ ↑ Hq) b m)
    • f_equal (Q.(GFace) (S k) (S q) (⇑ Hq) a)
      (splitBaseFace (S k) r (Hr ↕ ↑ Hq) b m))
    • Q.(GFaceCoh) (S k) (S q) (⇑ Hq) (S r) (⇑ Hr) a b
      (splitBaseMap (S (S k)) m) =
  f_equal (splitBaseMap k) (P.(GFaceCoh) k q Hq r Hr a b m)
    • (splitBaseFace k r (Hr ↕ Hq) b (P.(GFace) (S k) (S q) (⇑ Hq) a m)
      • f_equal (Q.(GFace) (S k) (S r) (⇑ (Hr ↕ Hq)) b)
        (splitBaseFace (S k) (S q) (⇑ Hq) a m)).
Proof.
  pose (square := @composeForwardFaceSquare
    (P.(G0) k) (P.(G0) (S k)) (P.(G0) (S (S k)))
    (D.(G0) k) (D.(G0) (S k)) (D.(G0) (S (S k)))
    (Q.(G0) (S k)) (Q.(G0) (S (S k))) (Q.(G0) (S (S (S k))))
    (keptResidualMap p F k) (keptResidualMap p F (S k)) (keptResidualMap p F (S (S k)))
    (phi k) (phi (S k)) (phi (S (S k)))
    (P.(GFace) k q Hq a) (P.(GFace) k r (Hr ↕ Hq) b)
    (P.(GFace) (S k) r (Hr ↕ ↑ Hq) b) (P.(GFace) (S k) (S q) (⇑ Hq) a)
    (D.(GFace) k q Hq a) (D.(GFace) k r (Hr ↕ Hq) b)
    (D.(GFace) (S k) r (Hr ↕ ↑ Hq) b) (D.(GFace) (S k) (S q) (⇑ Hq) a)
    (Q.(GFace) (S k) (S q) (⇑ Hq) a) (Q.(GFace) (S k) (S r) (⇑ (Hr ↕ Hq)) b)
    (Q.(GFace) (S (S k)) (S r) (⇑ (Hr ↕ ↑ Hq)) b)
    (Q.(GFace) (S (S k)) (S (S q)) (⇑ (⇑ Hq)) a)
    (keptResidualFace p F k q Hq a) (keptResidualFace p F k r (Hr ↕ Hq) b)
    (keptResidualFace p F (S k) r (Hr ↕ ↑ Hq) b)
    (keptResidualFace p F (S k) (S q) (⇑ Hq) a)
    (phiFace k q Hq a) (phiFace k r (Hr ↕ Hq) b)
    (phiFace (S k) r (Hr ↕ ↑ Hq) b) (phiFace (S k) (S q) (⇑ Hq) a)
    (P.(GFaceCoh) k q Hq r Hr a b)
    (D.(GFaceCoh) k q Hq r Hr a b)
    (Q.(GFaceCoh) (S k) (S q) (⇑ Hq) (S r) (⇑ Hr) a b) m).
  pose proof (keptResidualFaceCoh p F k q Hq r Hr a b m) as sourceSquare.
  pose (half := square sourceSquare).
  unfold keptResidualPresentation, MatchingPartialPresentation, MatchingPartialDiagram in half.
  pose (full := half ltac:(exact_no_check
    (residualShiftFaceCoh MD U V alpha k q Hq r Hr a b
      (keptResidualMap p F (S (S k)) m)))).
  now exact_no_check full.
Defined.

Local Transparent keptResidualMap residualShiftCell keptResidualFace residualShiftFace.

Lemma splitBaseFaceFormula k q (Hq: q <= k) a (m: P.(G0) (S k)):
  f_equal (shiftPrefixBridge p k F)
      (eq_sym (keepMap (residualMap (S p) F (wgen k q a)) m))
    • shiftPrefixBridgeFace p F k q Hq a
      (keepMatching (shiftedPrefix (S p) (S k) F) m)
  = splitBaseFace k q Hq a m.
Proof.
  unfold splitBaseFace, keptResidualFace, shiftPrefixBridgeFace.
  rewrite eq_trans_map_distr.
  rewrite (residualShiftFaceRelation MD U V alpha k q Hq a
    (keptResidualMap p F (S k) m) (shiftPrefixResidualFace p k q Hq a)).
  change (f_equal (shiftPrefixBridge p k F)
      (eq_sym (keepMap (residualMap (S p) F (wgen k q a)) m)))
    with (f_equal (fun x => phi k
      (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) k) F x))
      (eq_sym (keepMap (residualMap (S p) F (wgen k q a)) m))).
  rewrite <- f_equal_compose.
  lazymatch goal with
  | |- @eq _ (@eq_trans _ _ _ _ ?u (@eq_trans _ _ _ _ ?v ?w)) _ =>
    let reassoc := constr:(eq_sym (eqTransAssoc u v w)) in
    now exact_no_check reassoc
  end.
Defined.
Local Transparent matchingCompEquiv keepMatching mapMatching.
End NormalizedBase.

Unset Keyed Unification.

(** Faces of the partial matching split equivalence and their coherence. *)

Section NormalizedSplit.
Context {A: HSet} (p: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation P := (MatchingPartialPresentation (S p) F).
Local Abbreviation Q := (MatchingStepPresentation p F).

Local Opaque matchingCompEquiv keepMatching mapMatching.

(** Both paths use the bridge instance read from the second path. *)
Local Definition matchingPartialSplitFaceRaw k q (Hq: q <= k) a (m: P.(G0) (S k)) := ltac:(
  pose (tail := matchingStepBridgeFace p F k q Hq a
    (splitMatching (shiftedPrefix (S p) (S k) F) m));
  lazymatch type of tail with
  | @eq _ (?bridge _) _ =>
    let head := constr:(f_equal bridge
      (splitNaturality (residualMap (S p) F (wgen k q a)) m)) in
    let composed := constr:(head • tail) in
    now exact composed
  end).

Definition matchingPartialSplitFace k q (Hq: q <= k) a (m: P.(G0) (S k)):
  matchingPartialSplitEquiv p F k (P.(GFace) k q Hq a m) =
    Q.(GFace) k q Hq a (matchingPartialSplitEquiv p F (S k) m).
Proof.
  change (matchingStepBridge p F k
    (splitMatching (shiftedPrefix (S p) k F)
      (mapMatching (residualMap (S p) F (wgen k q a)) m)) =
    matchingStepFace p F k q Hq a (matchingStepBridge p F (S k)
      (splitMatching (shiftedPrefix (S p) (S k) F) m))).
  pose proof (matchingPartialSplitFaceRaw k q Hq a m) as witness.
  lazymatch type of witness with @eq ?S ?x ?y =>
    lazymatch goal with |- @eq ?T ?x' ?y' =>
      constr_eq S T; constr_eq x x'; constr_eq y y'
    end
  end.
  now exact witness.
Defined.

Local Lemma mapConcatReadout {X Y: Type} (f: X -> Y) {x y z: X}
  (l: x = y) (q: y = z) (u: f x = f y) (v: f y = f z)
  (hu: f_equal f l = u) (hv: f_equal f q = v):
  f_equal f (l • q) = u • v.
Proof. destruct hu, hv. now apply eq_trans_map_distr. Defined.

Local Definition splitFaceBaseSecond k q (Hq: q <= k) a (m: P.(G0) (S k)) :=
  matchingStepBridgeFaceBase p F k q Hq a
    (splitMatching (shiftedPrefix (S p) (S k) F) m).

Lemma matchingPartialSplitFaceBase k q (Hq: q <= k) a (m: P.(G0) (S k)):
  f_equal (fun z => z.1)
    (matchingPartialSplitFace k q Hq a m) =
    f_equal (shiftPrefixBridge p k F)
      (eq_sym (keepMap (residualMap (S p) F (wgen k q a)) m))
    • shiftPrefixBridgeFace p F k q Hq a
        (keepMatching (shiftedPrefix (S p) (S k) F) m).
Proof.
  unfold matchingPartialSplitFace, matchingPartialSplitFaceRaw.
  lazymatch goal with
  | |- @eq _
      (@f_equal ?X ?Y ?f ?x ?z (@eq_trans _ _ ?y _ ?g ?h))
      (@eq_trans _ _ _ _ ?u ?v) =>
    refine (@mapConcatReadout X Y f x y z g h u v _ _)
  end.
  - lazymatch goal with
    | |- @eq _
        (@f_equal _ _ ?read _ _ (@f_equal ?S _ ?bridge _ _ ?path))
        (@f_equal _ _ ?baseBridge _ _ _) =>
      let mapped := constr:(f_equal_compose bridge read path) in
      let projected := constr:(eq_sym (f_equal_compose
        (fun s: S => s.1) baseBridge path)) in
      pose (first := mapped);
      pose (second := projected)
    end.
    pose (third := f_equal (fun e => f_equal (shiftPrefixBridge p k F) e)
      (splitNaturalityBase (residualMap (S p) F (wgen k q a)) m)).
    now exact_no_check (first • (second • third)).
  - pose proof (splitFaceBaseSecond k q Hq a m) as secondReadout.
    now exact_no_check secondReadout.
Defined.

Lemma matchingPartialSplitFaceCell k q (Hq: q <= k) (a: A) (m: P.(G0) (S k)) (c: A):
  ltac:(let path := constr:(matchingPartialSplitFace k q Hq a m) in
    lazymatch type of path with
    | @eq ?carrier _ _ => exact (f_equal (fun z: carrier => (z.2 c).1) path = eq_refl)
    end).
Proof.
  unfold matchingPartialSplitFace, matchingPartialSplitFaceRaw.
  lazymatch goal with
  | |- @eq _
      (@f_equal ?X ?Y ?f ?x ?z (@eq_trans _ _ ?y _ ?g ?h)) _ =>
    refine (@mapConcatReadout X Y f x y z g h eq_refl eq_refl _ _)
  end.
  - lazymatch goal with
    | |- @eq _ (@f_equal _ _ ?read _ _ (@f_equal _ _ ?bridge _ _ ?path)) _ =>
      let mapped := constr:(f_equal_compose bridge read path) in
      pose (first := mapped)
    end.
    pose (second := splitNaturalityTop (residualMap (S p) F (wgen k q a)) m c).
    now exact_no_check (first • second).
  - pose (readout := matchingStepBridgeFaceCell p F k q Hq a
      (splitMatching (shiftedPrefix (S p) (S k) F) m) c).
    now exact_no_check readout.
Defined.

Lemma matchingPartialSplitMapPathCell k {m n: P.(G0) k} (h: m = n) c:
  f_equal (fun z: MatchingStep p F k => (z.2 c).1)
    (f_equal (matchingPartialSplitEquiv p F k) h) =
  f_equal (fun z: P.(G0) k => matchingValue z None (wskip c (wid p))) h.
Proof. now destruct h. Defined.

Lemma matchingPartialSplitExchangeCell k q (Hq: q <= k) r (Hr: r <= q) a b
  (m: P.(G0) (S (S k))) c:
  f_equal (fun z: MatchingStep p F k => (z.2 c).1)
    (f_equal (matchingPartialSplitEquiv p F k) (P.(GFaceCoh) k q Hq r Hr a b m)) =
  (ofPsfTot A (wholeCellDiagram p F)).(GFaceCoh) k q Hq r Hr a b
    ((matchingPartialSplitEquiv p F (S (S k)) m).2 c).1.
Proof.
  lazymatch goal with
  | |- @eq _ (@f_equal _ _ ?read _ _ (@f_equal _ _ ?forward _ _ ?e)) _ =>
    pose (head := f_equal_compose forward read e)
  end.
  pose (tail := matchingPartialExchangeReadout (S p) F k q Hq r Hr a b m
    None (wskip c (wid p))).
  now exact_no_check (head • tail).
Defined.

Local Definition matchingPartialSplitFaceBaseFormula k q (Hq: q <= k) a
  (m: P.(G0) (S k)) := ltac:(
  pose (base := matchingPartialSplitFaceBase k q Hq a m);
  pose (norm := splitBaseFaceFormula p F k q Hq a m);
  lazymatch type of base with
  | @eq ?T ?start ?middle =>
    lazymatch type of norm with
    | @eq _ _ ?finish =>
      exact (@eq_trans T start middle finish base ltac:(exact_no_check norm))
    end
  end).

Local Transparent matchingCompEquiv keepMatching mapMatching.

Local Ltac rewriteTypedReadout actual comparison :=
  lazymatch type of comparison with
  | @eq _ _ ?result =>
    let carrier := type of actual in
    let aligned := fresh "aligned" in
    assert (aligned : @eq carrier actual ltac:(exact_no_check result))
      by exact_no_check comparison;
    rewrite aligned; clear aligned
  end.

Local Ltac rewriteFacePathAt actual cell :=
  lazymatch actual with
  | @f_equal _ _ _ _ _
      (@matchingPartialSplitFace ?level ?slot ?bound ?color ?point) =>
    let proof := lazymatch cell with
      | None => constr:(matchingPartialSplitFaceBaseFormula level slot bound color
          ltac:(exact_no_check point))
      | Some ?c => constr:(matchingPartialSplitFaceCell level slot bound color
          ltac:(exact_no_check point) c)
      end in
    rewriteTypedReadout actual proof
  end.

Local Ltac rewriteFacePath index cell :=
  lazymatch goal with
  | |- @eq _
      (@eq_trans _ _ _ _
        (@eq_trans _ _ _ _ ?lowLeft (@f_equal _ _ _ _ _ ?highLeft)) _)
      (@eq_trans _ _ _ _ _
        (@eq_trans _ _ _ _ ?lowRight (@f_equal _ _ _ _ _ ?highRight))) =>
    let actual := lazymatch index with
      | 0 => lowLeft | 1 => highLeft | 2 => lowRight | 3 => highRight
      end in
    rewriteFacePathAt actual cell
  end.

Local Ltac composeFacePaths first second :=
  lazymatch type of first with
  | @eq ?T ?x ?y =>
    lazymatch type of second with
    | @eq ?S ?mid ?z =>
      let checked := constr:(ltac:(
        first [constr_eq T S |
          let carrier := eval lazy beta iota zeta delta [MatchingStep MatchingStepPresentation
            GpdCone.conePresentation G0] in T in
          let other := eval lazy beta iota zeta delta [MatchingStep MatchingStepPresentation
            GpdCone.conePresentation G0] in S in
          constr_eq carrier other];
        constr_eq y mid; exact tt) : unit) in
      constr:(@eq_trans T x y z first second)
    end
  end.

Local Ltac mapFacePath path atLevel action :=
  lazymatch type of path with
  | @eq ?X ?x ?y =>
    lazymatch type of atLevel with
    | @eq ?Y _ _ =>
      constr:(@f_equal X Y ltac:(exact_no_check action) x y path)
    end
  end.

Local Polymorphic Lemma projT1Trans {X: Type} {Y: X -> Type}
  {x y z: sigT Y} (e: x = y) (h: y = z):
  projT1_eq (e • h) = projT1_eq e • projT1_eq h.
Proof. now destruct e, h. Defined.

Local Ltac distributeBaseReadout :=
  multimatch goal with
  | |- context [@projT1_eq ?X ?Y ?x ?z ?composite] =>
    lazymatch composite with
    | @eq_trans _ _ ?y _ ?e ?h =>
      let actual := constr:(@projT1_eq X Y x z ltac:(exact_no_check composite)) in
      let proof := constr:(@projT1Trans X Y x y z e h) in
      rewriteTypedReadout actual proof
    end
  end.

Local Ltac distributeCellReadout :=
  multimatch goal with
  | |- context [@f_equal ?X ?Y ?f ?x ?z ?composite] =>
    lazymatch composite with
    | @eq_trans ?S ?a ?b ?c ?e ?h =>
      let actual := constr:(@f_equal X Y f x z ltac:(exact_no_check composite)) in
      let proof := constr:(@eq_trans_map_distr S Y a b c ltac:(exact_no_check f) e h) in
      rewriteTypedReadout actual proof
    end
  end.

Local Ltac rewriteStepFaceReadoutAt actual cell :=
  lazymatch actual with
  | @f_equal _ _ ?read _ _
      (@f_equal ?domain _ ?face _ _ ?path) =>
    lazymatch face with @GFace _ _ ?level ?slot ?bound ?color =>
      let composed := constr:(f_equal_compose face read path) in
      let higher := lazymatch cell with
        | None => constr:(fun z: domain => z.1)
        | Some ?c => constr:(fun z: domain => (z.2 c).1)
        end in
      let projectedFace := lazymatch cell with
        | None => constr:((MatchingPartialPresentation p F).(GFace)
            (S level) (S slot) (⇑ bound) color)
        | Some _ => constr:((ofPsfTot A (wholeCellDiagram p F)).(GFace)
            level slot bound color)
        end in
      let decomposed := constr:(eq_sym (f_equal_compose higher projectedFace path)) in
      rewriteTypedReadout actual composed;
      lazymatch type of composed with
      | @eq _ _ ?intermediate => rewriteTypedReadout intermediate decomposed
      end
    end
  end.

Local Ltac rewriteStepFaceReadouts cell :=
  lazymatch goal with
  | |- @eq _
      (@eq_trans _ _ _ _ (@eq_trans _ _ _ _ _ ?upperLeft) _)
      (@eq_trans _ _ _ _ _ (@eq_trans _ _ _ _ _ ?upperRight)) =>
    rewriteStepFaceReadoutAt upperLeft cell;
    rewriteStepFaceReadoutAt upperRight cell
  end.

Section FaceCoherenceData.
Context (k q: nat) (Hq: q <= k) (r: nat) (Hr: r <= q) (a b: A)
  (m: P.(G0) (S (S k))).

Local Opaque matchingCompEquiv keepMatching mapMatching matchingStepBridge matchingStepFace.

Local Definition lowerLeft := matchingPartialSplitFace k q Hq a
  (P.(GFace) (S k) r (Hr ↕ ↑ Hq) b m).
Local Definition upperLeft := ltac:(
  let path := constr:(matchingPartialSplitFace (S k) r (Hr ↕ ↑ Hq) b m) in
  lazymatch type of lowerLeft with
  | @eq _ _ (?action _) =>
    let mapped := mapFacePath path lowerLeft action in exact mapped
  end).
Local Definition target := Q.(GFaceCoh) k q Hq r Hr a b
  (matchingPartialSplitEquiv p F (S (S k)) m).
Local Definition leftPrefix := ltac:(let path := composeFacePaths lowerLeft upperLeft in
  exact path).
Local Definition left := ltac:(let path := composeFacePaths leftPrefix target in
  exact path).

Local Definition source := f_equal (matchingPartialSplitEquiv p F k)
  (P.(GFaceCoh) k q Hq r Hr a b m).
Local Definition lowerRight := matchingPartialSplitFace k r (Hr ↕ Hq) b
  (P.(GFace) (S k) (S q) (⇑ Hq) a m).
Local Definition upperRight := ltac:(
  let path := constr:(matchingPartialSplitFace (S k) (S q) (⇑ Hq) a m) in
  lazymatch type of lowerRight with
  | @eq _ _ (?action _) =>
    let mapped := mapFacePath path lowerRight action in exact mapped
  end).
Local Definition rightSuffix := ltac:(let path := composeFacePaths lowerRight upperRight in
  exact path).
Local Definition right := ltac:(let path := composeFacePaths source rightSuffix in
  exact path).

Local Transparent matchingCompEquiv keepMatching mapMatching matchingStepBridge matchingStepFace.

Local Polymorphic Lemma expandFaceSquare {T: Type} {x0 x1 x2 x3 y1 y2: T}
  {n0: x0 = x1} {n1: x1 = x2} {n2: x2 = x3}
  {n3: x0 = y1} {n4: y1 = y2} {n5: y2 = x3}
  (normal: (n0 • n1) • n2 = n3 • (n4 • n5))
  {l0: x0 = x1} {l1: x1 = x2} {l2: x2 = x3}
  {r0: x0 = y1} {r1: y1 = y2} {r2: y2 = x3}
  (h0: l0 = n0) (h1: l1 = n1) (h2: l2 = n2)
  (h3: r0 = n3) (h4: r1 = n4) (h5: r2 = n5):
  (l0 • l1) • l2 = r0 • (r1 • r2).
Proof. destruct h0, h1, h2, h3, h4, h5. now exact normal. Defined.

Local Definition normalBaseSquare := splitBaseFaceCoh p F k q Hq r Hr a b m.
Local Definition leftLowerReadout := matchingPartialSplitFaceBaseFormula k q Hq a
  ltac:(exact_no_check (P.(GFace) (S k) r (Hr ↕ ↑ Hq) b m)).
Local Definition leftUpperReadout := matchingPartialSplitFaceBaseFormula (S k) r (Hr ↕ ↑ Hq) b m.
Local Definition rightLowerReadout := matchingPartialSplitFaceBaseFormula k r (Hr ↕ Hq) b
  ltac:(exact_no_check (P.(GFace) (S k) (S q) (⇑ Hq) a m)).
Local Definition rightUpperReadout := matchingPartialSplitFaceBaseFormula (S k) (S q) (⇑ Hq) a m.
Local Definition exchangeBaseReadout := matchingStepExchangeBase p F k q Hq r Hr a b
  ltac:(exact_no_check (matchingPartialSplitEquiv p F (S (S k)) m)).

Local Ltac liftedBaseAction witness normalized :=
  lazymatch type of witness with @eq (@eq ?X ?x ?y) _ _ =>
    lazymatch normalized with @f_equal _ _ ?action _ _ _ =>
      lazymatch type of action with ?domain -> ?codomain =>
        let guard := constr:(ltac:(constr_eq X domain; exact tt) : unit) in
        constr:(@f_equal domain codomain action
          ltac:(exact_no_check x) ltac:(exact_no_check y))
      end
    end
  end.

Local Definition leftBasePathMap := ltac:(
  lazymatch type of normalBaseSquare with
  | @eq _ (@eq_trans _ _ _ _ (@eq_trans _ _ _ _ _ ?upper) _) _ =>
    let mapped := liftedBaseAction leftUpperReadout upper in exact mapped
  end).

Local Definition rightBasePathMap := ltac:(
  lazymatch type of normalBaseSquare with
  | @eq _ _ (@eq_trans _ _ _ _ _ (@eq_trans _ _ _ _ _ ?upper)) =>
    let mapped := liftedBaseAction rightUpperReadout upper in exact mapped
  end).

Local Opaque leftBasePathMap rightBasePathMap leftUpperReadout rightUpperReadout.

Local Ltac applyBasePathMap map witness :=
  lazymatch type of map with
  | ?domain -> ?codomain =>
    lazymatch type of witness with
    | @eq ?input ?l ?r =>
      let guard := constr:(ltac:(constr_eq domain input; exact tt) : unit) in
      constr:(@f_equal domain codomain map
        ltac:(exact_no_check l) ltac:(exact_no_check r) ltac:(exact_no_check witness))
    end
  end.

Local Definition leftLiftedBaseReadout := ltac:(
  let proof := applyBasePathMap leftBasePathMap leftUpperReadout in exact proof).
Local Definition rightLiftedBaseReadout := ltac:(
  let proof := applyBasePathMap rightBasePathMap rightUpperReadout in exact proof).

Local Transparent leftBasePathMap rightBasePathMap leftUpperReadout rightUpperReadout.

Local Definition projectedBaseSquare := ltac:(
  let normal := constr:(normalBaseSquare) in
  let lowLeft := constr:(leftLowerReadout) in
  let lowRight := constr:(rightLowerReadout) in
  let exchange := constr:(exchangeBaseReadout) in
  let start := ltac:(fun h => lazymatch type of h with @eq _ ?head _ => head end) in
  lazymatch type of normal with
  | @eq _
    (@eq_trans ?T ?x0 ?x2 ?x3 (@eq_trans _ _ ?x1 _ ?n0 ?n1) ?n2)
    (@eq_trans _ _ ?y1 _ ?n3 (@eq_trans _ _ ?y2 _ ?n4 ?n5)) =>
    let liftedLeft := constr:(leftLiftedBaseReadout) in
    let liftedRight := constr:(rightLiftedBaseReadout) in
    let l0 := start lowLeft in
    let l1 := start liftedLeft in
    let l2 := start exchange in
    let r1 := start lowRight in
    let r2 := start liftedRight in
    let proof := constr:(@expandFaceSquare T
      ltac:(exact_no_check x0) ltac:(exact_no_check x1)
      ltac:(exact_no_check x2) ltac:(exact_no_check x3)
      ltac:(exact_no_check y1) ltac:(exact_no_check y2)
      n0 n1 n2 n3 n4 n5 normal
      ltac:(exact_no_check l0) ltac:(exact_no_check l1) ltac:(exact_no_check l2) n3
      ltac:(exact_no_check r1) ltac:(exact_no_check r2)
      ltac:(exact_no_check lowLeft) ltac:(exact_no_check liftedLeft)
      ltac:(exact_no_check exchange) eq_refl
      ltac:(exact_no_check lowRight) ltac:(exact_no_check liftedRight)) in
    exact proof
  end).

Local Definition facePathExtensionality := ltac:(
  lazymatch type of left with
  | @eq _ ?x ?y =>
    let extensionality := constr:(@GpdCone.attachmentPathExt A
      ((MatchingPartialPresentation p F).(G0) (S k))
      ((wholeCellDiagram p F).(pfObj) k) ((MatchingPartialPresentation p F).(G0) k)
      (fun c => (MatchingPartialPresentation p F).(GFace) k 0 leR_O c)
      (partialBoundary p F k) x y left right) in
    exact extensionality
  end).

Local Definition baseReadoutGoal: Type := ltac:(
  lazymatch type of facePathExtensionality with ?base -> _ => exact base end).
Local Definition cellReadoutGoal: Type := ltac:(
  lazymatch type of facePathExtensionality with _ -> ?cells -> _ => exact cells end).

Local Lemma coherentBase: baseReadoutGoal.
Proof.
  unfold baseReadoutGoal.
  unfold left, leftPrefix, right, rightSuffix.
    Local Opaque lowerLeft upperLeft target source lowerRight upperRight.
    do 4 distributeBaseReadout.
    unfold projT1_eq.
    Local Transparent lowerLeft upperLeft target source lowerRight upperRight.
    unfold lowerLeft, upperLeft, target, source, lowerRight, upperRight.
    rewriteStepFaceReadouts (@None A).
    Local Opaque matchingCompEquiv keepMatching mapMatching.
    lazymatch goal with
    | |- @eq _ _ (@eq_trans _ _ _ _ ?actual _) =>
        lazymatch actual with
        | f_equal ?read (f_equal ?forward ?path) =>
            lazymatch forward with
            | @eqvFun _ _ (@matchingPartialSplitEquiv _ _ _ ?level) =>
                lazymatch type of forward with
                | ?domain -> _ =>
                    let composed := constr:(fun x: domain => read (forward x)) in
                    let comparison := constr:(f_equal_compose forward read path) in
                    rewriteTypedReadout actual comparison;
                    change composed with (splitBaseMap p F level)
                end
            end
        end
    end.
    Local Transparent matchingCompEquiv keepMatching mapMatching.
    lazymatch goal with
    | |- @eq _ (@eq_trans _ _ _ _ (@eq_trans _ _ _ _ ?p _) _) _ =>
      lazymatch p with
      | @f_equal _ _ _ _ _ (@matchingPartialSplitFace ?level ?slot ?bound ?color ?point) =>
        pose proof (matchingPartialSplitFaceBaseFormula level slot bound color
          ltac:(exact_no_check point)) as lowReadout
      end
    end.
    pose proof projectedBaseSquare as witness.
    lazy beta iota zeta delta [leftBasePathMap rightBasePathMap
      GDom Dom MatchingStep MatchingStepPresentation GpdCone.coneObject
      GpdCone.conePresentation GpdCone.coneFace gsigT gpiT hpaths hgpdOfHSet
      ofPsfTot ofPsf G0 GFace projT1 splitBaseMap]
      in witness |- *.
    change (⇑ Hr ↕ ⇑ Hq) with (⇑ (Hr ↕ Hq)) in witness.
    change (P.(G0) k).(GDom) with
      (MatchingObject (shiftedPrefix (S p) k F)).(GDom) in witness.
    lazy beta iota zeta delta [GDom] in witness |- *.
    lazymatch type of witness with @eq ?T ?l ?r =>
      lazymatch goal with |- @eq ?S ?l' ?r' =>
        constr_eq T S; constr_eq l l'; constr_eq r r'
      end
    end.
    now exact witness.
Defined.

Local Lemma coherentCell: cellReadoutGoal.
Proof.
  unfold cellReadoutGoal.
  intro c. unfold left, leftPrefix, right, rightSuffix.
    Local Opaque lowerLeft upperLeft target source lowerRight upperRight.
    do 4 distributeCellReadout.
    Local Transparent lowerLeft upperLeft target source lowerRight upperRight.
    unfold lowerLeft, upperLeft, target, source, lowerRight, upperRight.
    rewriteStepFaceReadouts (Some c).
    rewrite matchingPartialSplitExchangeCell.
    lazymatch goal with
    | |- @eq _ (@eq_trans _ _ _ _ _ ?actual) _ =>
      lazymatch actual with
      | @f_equal _ _ _ _ _ (@GFaceCoh _ _ _ _ _ _ _ _ _ ?point) =>
        let comparison := constr:(matchingStepExchangeCell p F k q Hq r Hr a b
          ltac:(exact_no_check point) c) in
        rewriteTypedReadout actual comparison
      end
    end.
    cbn [f_equal].
    rewriteFacePath 0 (Some c).
    rewriteFacePath 1 (Some c).
    rewriteFacePath 2 (Some c).
    rewriteFacePath 3 (Some c).
    cbn [f_equal]. now rewrite eq_trans_refl_l, eq_trans_refl_r.
Defined.

Lemma matchingPartialSplitFaceCoh:
  ltac:(let carrier := type of left in let other := type of right in
    constr_eq carrier other; exact (@eq carrier left right)).
Proof.
  now exact (facePathExtensionality coherentBase coherentCell).
Defined.

End FaceCoherenceData.
Local Opaque matchingCompEquiv keepMatching mapMatching.

Definition matchingPartialSplitMapPathBase k {m n: P.(G0) k} (h: m = n) :=
  f_equal_compose (matchingPartialSplitEquiv p F k)
    (fun z: MatchingStep p F k => z.1) h.

Local Lemma matchingStepFaceBaseAp k q (Hq: q <= k) a
  {m n: Q.(G0) (S k)} (h: m = n):
  f_equal (fun z: MatchingStep p F k => z.1)
    (f_equal (Q.(GFace) k q Hq a) h) =
  f_equal ((MatchingPartialPresentation p F).(GFace) (S k) (S q) (⇑ Hq) a)
    (f_equal (fun z: MatchingStep p F (S k) => z.1) h).
Proof. now destruct h. Defined.

Local Lemma matchingStepFaceCellAp k q (Hq: q <= k) a
  {m n: Q.(G0) (S k)} (h: m = n) c:
  f_equal (fun z: MatchingStep p F k => (z.2 c).1)
    (f_equal (Q.(GFace) k q Hq a) h) =
  f_equal ((ofPsfTot A (wholeCellDiagram p F)).(GFace) k q Hq a)
    (f_equal (fun z: MatchingStep p F (S k) => (z.2 c).1) h).
Proof. now destruct h. Defined.

Lemma matchingStepPathExt k {s t: MatchingStep p F k} (u v: s = t)
  (basePaths: f_equal (fun z: MatchingStep p F k => z.1) u =
    f_equal (fun z: MatchingStep p F k => z.1) v)
  (cellPaths: forall c, f_equal (fun z: MatchingStep p F k => (z.2 c).1) u =
    f_equal (fun z: MatchingStep p F k => (z.2 c).1) v): u = v.
Proof.
  now exact (GpdCone.attachmentPathExt
    (fun c => (MatchingPartialPresentation p F).(GFace) k 0 leR_O c)
    (partialBoundary p F k) u v basePaths cellPaths).
Defined.

Local Transparent matchingCompEquiv keepMatching mapMatching.

End NormalizedSplit.
