(** Boundaries under the partial matching split equivalence: the split maps
    the partial boundary of a whole cell to the matching-step boundary of its
    shift, compatibly with faces. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics Funext.
From Bonak.Lib Require Import HSet HGpd SigT Notation RewLemmas FinitePrefix
  Equiv NatLemmas LeSProp.
From Bonak.Category Require Import Category SequentialFunctor.
From Bonak.Category.Bicategory Require Import PathDiagramLemmas.
From Bonak.Category.Bicategory Require LocallyDiscrete
  LocallyDiscretePseudofunctor PseudofunctorOps.
From Bonak.Presheaf Require Import νSemiShape WordTensor.
From Bonak.Presentation.Gpd Require Import Presentation.
From Bonak.Presentation.PresheafEquiv.Gpd Require Import Pseudofunctor.
From Bonak.Indexed.ReedyEquiv.Gpd Require Import Cone.
From Bonak.Reedy.Gpd Require Import Reedy PathAlgebra Matching Shift Pullback.
From Bonak.Indexed.ReedyEquiv.Gpd.Target Require Import ShiftedPrefix
  PullbackReindex MatchingSplit MatchingPartialSplit MatchingPartialSplitFace.

Set Primitive Projections.
Local Set Universe Polymorphism.
Local Unset Universe Minimization ToSet.
Set Printing Projections.
Import FinitePrefix WordTensor.

(** The kept and final boundary comparisons through law repacks of the
    truncated diagrams. *)
Set Keyed Unification.

Local Lemma keepBoundaryPath {A: HSet} {p: nat} (D: Diagram A (S (S p)))
  (x: cells D None) {i j: Index p}
  (f: Word A (rank i) (rank j)) (g: Word A (rank j) p):
  matchingPath (matchingMap (shiftDiagram D) x) f g =
    matchingPath (keepMatching (truncateDiagram D) (matchingMap D x)) f g.
Proof.
  pose proof (matchingPathSquares (shiftDiagram (truncateDiagram D))
    (keepBoundary D x) i j f g) as h.
  refine (eq_sym (eq_trans_refl_l
    (matchingPath (matchingMap (shiftDiagram D) x) f g)) • _).
  refine (eq_sym (f_equal
    (fun v => f_equal (restrict (shiftDiagram (truncateDiagram D)) f) v
      • matchingPath (matchingMap (shiftDiagram D) x) f g)
    (keepBoundaryValue D x j g)) • _).
  refine (h • _).
  now exact (f_equal
    (fun v => matchingPath (keepMatching (truncateDiagram D) (matchingMap D x)) f g • v)
    (keepBoundaryValue D x i (wcomp g f))).
Defined.

Section KeptBoundary.
Context {A: HSet} (p k: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation Vfull := (shiftPrefixFunctor A (S (S p)) k).
Local Abbreviation Ufull := (shiftFunctor A (S p)).
Local Abbreviation U0 :=
  (SequentialFunctor.truncateFunctor (Op (νSemiShape A))
    (PrefixCategory A (S (S p))) (fun n => n) Ufull).
Local Abbreviation L2 := (pullbackDiagram U0 (pullbackDiagram Vfull F)).
Local Abbreviation D := (shiftedPrefix (S (S p)) k F).
Local Abbreviation oldBoundary x :=
  (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x)).
Local Abbreviation truncatedBoundary x :=
  (keepMatching (truncateDiagram D) (matchingMap D x)).
Local Abbreviation newBoundary x :=
  (matchingMap (shiftDiagram D) x).

(** Instantiate the generic path comparison before checking the
    dependent endpoints of the shifted prefix. *)
Local Lemma keepBoundaryPathPrefix (x: F.(pfObj) (S p + k)) {i j: Index p}
  (f: Word A (rank i) (rank j)) (g: Word A (rank j) p):
  matchingPath (newBoundary x) f g = matchingPath (truncatedBoundary x) f g.
Proof.
  pose proof (@keepBoundaryPath A p D x i j f g) as path.
  now exact path.
Defined.

Local Lemma inputKeepBoundarySquares (x: F.(pfObj) (S p + k)):
  @ComparisonSquares A p L2
    (matchingTruncateInput Vfull F (oldBoundary x))
    (pullbackMatchingUntruncate (pullbackDiagram Vfull F) Ufull (newBoundary x))
    (fun i g => eq_refl).
Proof.
  intros i j f g.
  pose proof (keepBoundaryPathPrefix x f g) as path.
  pose proof (keepMatchingPath (truncateDiagram D) (matchingMap D x) f g) as r.
  pose proof (keepMatchingPath (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x) f g) as r'.
  lazymatch type of r with _ = ?u =>
    lazymatch type of r' with _ = ?v => assert (agree : u = v) end
  end.
  { unfold partialBoundary.
    cbn [matchingPath Reedy.UniversePolymorphic.matchingPath
      matchingValue Reedy.UniversePolymorphic.matchingValue].
    now reflexivity. }
  pose proof (path • r • agree • eq_sym r') as comparison.
  cbn [f_equal matchingPath Reedy.UniversePolymorphic.matchingPath
    matchingTruncateInput pullbackMatchingUntruncate matchingLawRepack projT1 projT2]
    in comparison |- *.
  rewrite eq_trans_refl_l.
  unfold matchingPath, Reedy.UniversePolymorphic.matchingPath in comparison |- *.
  cbn [eq_trans] in comparison |- *.
  cbv beta iota zeta delta [restrict Reedy.UniversePolymorphic.restrict
    diagramData Reedy.UniversePolymorphic.diagramData shiftDiagram shiftedPrefix
    matchingTruncateInput pullbackMatchingUntruncate matchingLawRepack projT1 projT2]
    in comparison |- *.
  now exact comparison.
Defined.

Definition inputKeepBoundary (x: F.(pfObj) (S p + k)):
  matchingTruncateInput Vfull F (oldBoundary x) =
    pullbackMatchingUntruncate (pullbackDiagram Vfull F) Ufull (newBoundary x) :=
  matchingHomotopy L2
    (b := matchingTruncateInput Vfull F (oldBoundary x))
    (c := pullbackMatchingUntruncate (pullbackDiagram Vfull F) Ufull (newBoundary x))
    (fun i g => eq_refl) (inputKeepBoundarySquares x).

Lemma inputKeepBoundaryValue (x: F.(pfObj) (S p + k))
  (i: Index p) (g: Word A (rank i) p):
  f_equal (fun z: MatchingObject L2 => matchingValue z i g) (inputKeepBoundary x) = eq_refl.
Proof.
  now exact (matchingHomotopyValue L2
    (b := matchingTruncateInput Vfull F (oldBoundary x))
    (c := pullbackMatchingUntruncate (pullbackDiagram Vfull F) Ufull (newBoundary x))
    (fun i g => eq_refl)
    (inputKeepBoundarySquares x) i g).
Defined.
End KeptBoundary.

Section FinalBoundary.
Context {A: HSet} (p k: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation V := (shiftPrefixFunctor A (S p) (S k)).
Local Abbreviation Y := (shiftedPrefix p (S k) F).
Local Abbreviation boundary y := (matchingMap (shiftedPrefix (S p) (S k) F) y).

Definition finalUntruncateBoundary (y: F.(pfObj) (p + S k)):
  pullbackMatchingUntruncate F V (boundary y) = partialBoundary p F (S k) y :=
  matchingHomotopy Y
    (b := pullbackMatchingUntruncate F V (boundary y))
    (c := partialBoundary p F (S k) y) (fun i g => eq_refl)
    (fun i j f g => eq_trans_refl_l (matchingPath (boundary y) f g)).

Lemma finalUntruncateBoundaryValue (y: F.(pfObj) (p + S k))
  (i: Index p) (g: Word A (rank i) p):
  f_equal (fun z: MatchingObject Y => matchingValue z i g) (finalUntruncateBoundary y) = eq_refl.
Proof.
  now exact (matchingHomotopyValue Y
    (b := pullbackMatchingUntruncate F V (boundary y))
    (c := partialBoundary p F (S k) y) (fun i g => eq_refl)
    (fun i j f g => eq_trans_refl_l (matchingPath (boundary y) f g)) i g).
Defined.
End FinalBoundary.

(** The boundary of a shifted prefix cell agrees with the bridged kept
    boundary. *)


Section Boundary.
Context {A: HSet} (p k: nat)
  (F: PathDiagramFamily (Op (νSemiShape A))).

Local Abbreviation FD := (pathData _ _ F.(pfStr)).

Local Abbreviation U :=
  (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) k)).
Local Abbreviation V := (shiftPrefixFunctor A p (S k)).
Local Abbreviation UF :=
  (compFunctor (shiftFunctor A (S p)) (shiftPrefixFunctor A (S (S p)) k)).
Local Abbreviation VF := (shiftPrefixFunctor A (S p) (S k)).
Local Abbreviation α :=
  (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A)))
    U V (shiftPrefixFunctorEq p k)).
Local Abbreviation αF :=
  (@idToHom (functorCategory (PrefixCategory A (S p)) (Op (νSemiShape A)))
    UF VF (shiftPrefixFunctorEq (S p) k)).
Local Abbreviation UF0 :=
  (SequentialFunctor.truncateFunctor (Op (νSemiShape A))
    (PrefixCategory A (S (S p))) (fun n => n) (shiftFunctor A (S p))).

(** Restriction compares the component arrows in the shape category.
    It does not require equality between paths of functors. *)
Definition shiftPrefixNatTruncate: NatTrans U V := {|
  ncomp i := αF.(ncomp) (Some i);
  nnat i j f := αF.(nnat) (a := Some i) (b := Some j) f;
|}.

Lemma shiftPrefixNatTruncateEq: shiftPrefixNatTruncate = α.
Proof.
  apply natTransEq; intro i.
  change (αF.(ncomp) (Some i) = α.(ncomp) i).
  rewrite 2 natComponent.
  apply f_equal. now apply natUIP.
Defined.

Lemma shiftPrefixNatBase (i: Index p):
  α.(ncomp) i = αF.(ncomp) (Some i).
Proof.
  rewrite 2 natComponent.
  apply f_equal. now apply natUIP.
Defined.

Lemma shiftPrefixNatTop:
  αF.(ncomp) None =
    @idToHom (Op (νSemiShape A)) _ _ (eq_sym (Nat.add_succ_r p k)).
Proof.
  rewrite natComponent.
  apply f_equal. now apply natUIP.
Defined.

Local Abbreviation Vfull := (shiftPrefixFunctor A (S (S p)) k).
Local Abbreviation Ufull := (shiftFunctor A (S p)).
Local Abbreviation R2 := (pullbackDiagram (compFunctor UF0 Vfull) F).
Local Abbreviation UT :=
  (SequentialFunctor.truncateFunctor (Op (νSemiShape A)) (Op (νSemiShape A))
    (fun n => n) UF).
Local Abbreviation VT :=
  (SequentialFunctor.truncateFunctor (Op (νSemiShape A)) (Op (νSemiShape A))
    (fun n => n) VF).
Local Abbreviation aT := (truncateIndexTransformation UF VF αF).
Local Definition outputRepack :=
  @matchingTruncateOutput A p (Op (νSemiShape A)) Vfull F.

Local Definition flatMapTruncateSquares (b: MatchingObject R2):
  ComparisonSquares (pullbackDiagram V F)
    (b := mapMatching (pullbackMap F U V shiftPrefixNatTruncate) (outputRepack b))
    (c := mapMatching (pullbackMap F UT VT aT) b) (fun i f => eq_refl).
Proof.
  intros i j f g.
  cbn [f_equal matchingPath Reedy.UniversePolymorphic.matchingPath mapMatching
    mapPaths mapValues outputRepack matchingTruncateOutput matchingLawRepack projT1 projT2].
  now apply eq_trans_refl_l.
Defined.

Local Definition flatMapTruncate (b: MatchingObject R2):
  mapMatching (pullbackMap F U V shiftPrefixNatTruncate) (outputRepack b) =
    mapMatching (pullbackMap F UT VT aT) b :=
  matchingHomotopy (pullbackDiagram V F)
    (b := mapMatching (pullbackMap F U V shiftPrefixNatTruncate) (outputRepack b))
    (c := mapMatching (pullbackMap F UT VT aT) b)
    (fun i f => eq_refl) (flatMapTruncateSquares b).

Local Lemma flatMapTruncateValue (b: MatchingObject R2) i g:
  f_equal (fun z => matchingValue z i g) (flatMapTruncate b) = eq_refl.
Proof.
  now exact (matchingHomotopyValue (pullbackDiagram V F)
    (b := mapMatching (pullbackMap F U V shiftPrefixNatTruncate) (outputRepack b))
    (c := mapMatching (pullbackMap F UT VT aT) b)
    (fun i f => eq_refl) (flatMapTruncateSquares b) i g).
Defined.

Local Lemma actionOutputCompPath
  {b c: MatchingObject (pullbackDiagram UF0 (pullbackDiagram Vfull F))}
  (e: b = c) i g:
  f_equal (fun z => matchingValue z i g)
    (f_equal (fun b => matchingAction p (Op (νSemiShape A)) F U V α
      (outputRepack (matchingCompEquiv UF0 Vfull F b))) e) =
    f_equal (FD.(phom) (α.(ncomp) i)) (f_equal (fun b => matchingValue b i g) e).
Proof. now destruct e. Defined.

Local Lemma actionOutputPath {b c: MatchingObject R2} (e: b = c) i g:
  f_equal (fun z => matchingValue z i g)
    (f_equal (fun b => matchingAction p (Op (νSemiShape A)) F U V α (outputRepack b)) e) =
    f_equal (FD.(phom) (α.(ncomp) i)) (f_equal (fun b => matchingValue b i g) e).
Proof. now destruct e. Defined.

Definition shiftPrefixBoundary (x: F.(pfObj) (S p + k)):
  shiftPrefixBridge p k F
    (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x)) =
    partialBoundary p F (S k) (shiftPrefixCell p k F x).
Proof.
  change (matchingAction p (Op (νSemiShape A)) F U V α
    (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) k) F
      (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x))) =
    partialBoundary p F (S k) (shiftPrefixCell p k F x)).
  refine (f_equal (matchingAction p (Op (νSemiShape A)) F U V α)
    (matchingCompositeTruncate Vfull F
      (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x))) • _).
  refine (f_equal (fun b => matchingAction p (Op (νSemiShape A)) F U V α
    (outputRepack (matchingCompEquiv UF0 Vfull F b))) (inputKeepBoundary p k F x) • _).
  cbv beta iota zeta delta [shiftDiagram shiftedPrefix].
  Local Opaque MatchingObject matchingAction outputRepack matchingCompEquiv
    pullbackMatchingUntruncate matchingMap.
  lazymatch goal with |- @eq ?P (?act (?repack ?current)) ?rhs =>
    let ty := type of repack in
    lazymatch ty with forall _ : ?Dom, _ =>
      refine (@eq_trans P _ _ rhs
        (@f_equal Dom P (fun b: Dom => act (repack b)) current _ _) _)
    end
  end.
  now exact (matchingCompUntruncatedBoundary Ufull Vfull F x).
  Local Transparent MatchingObject matchingAction outputRepack matchingCompEquiv
    pullbackMatchingUntruncate matchingMap.
  refine (f_equal (fun β => matchingAction p (Op (νSemiShape A)) F U V β
    (outputRepack (pullbackMatchingUntruncate F UF (matchingMap (pullbackDiagram UF F) x))))
    (eq_sym shiftPrefixNatTruncateEq) • _).
  refine (flatMapTruncate
    (pullbackMatchingUntruncate F UF (matchingMap (pullbackDiagram UF F) x)) • _).
  refine (mapMatchingUntruncatedBoundary F UF VF αF x • _).
  refine (finalUntruncateBoundary p k F ((pullbackMap F UF VF αF).(mapCell) None x) • _).
  now exact (f_equal (partialBoundary p F (S k)) (phomEq FD shiftPrefixNatTop x)).
Defined.

Definition shiftPrefixBoundaryValues (x: F.(pfObj) (S p + k))
  (i: Index p) (g: Word A (rank i) p):
  matchingValue
    (shiftPrefixBridge p k F
      (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x))) i g =
  matchingValue (partialBoundary p F (S k) (shiftPrefixCell p k F x)) i g :=
  phomEq FD (shiftPrefixNatBase i) (FD.(phom) (UF.(fhom) (a := None) (b := Some i) g) x)
    • (eq_sym (pullbackNaturality F UF VF αF (i := Some i) (j := None) g x)
      • f_equal (FD.(phom) (VF.(fhom) (a := None) (b := Some i) g))
          (phomEq FD shiftPrefixNatTop x)).

Lemma shiftPrefixBoundaryValue (x: F.(pfObj) (S p + k)) i g:
  f_equal (fun z => matchingValue z i g) (shiftPrefixBoundary x) =
    shiftPrefixBoundaryValues x i g.
Proof.
  unfold shiftPrefixBoundary. rewrite 7 eq_trans_map_distr.
  rewrite (matchingActionMapPath p (Op (νSemiShape A)) F U V α
    (matchingCompositeTruncate Vfull F
      (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x))) i g).
  rewrite (matchingCompositeTruncateValue Vfull F
    (keepMatching (shiftedPrefix (S p) k F) (partialBoundary (S p) F k x)) i g).
  rewrite (actionOutputCompPath (inputKeepBoundary p k F x) i g).
  rewrite (inputKeepBoundaryValue p k F x i g).
  rewrite (actionOutputPath (matchingCompUntruncatedBoundary Ufull Vfull F x) i g).
  rewrite (matchingCompUntruncatedBoundaryValue Ufull Vfull F x i g).
  rewrite (matchingActionArrowPath p (Op (νSemiShape A)) F U V
    (eq_sym shiftPrefixNatTruncateEq)
    (outputRepack (pullbackMatchingUntruncate F UF (matchingMap (pullbackDiagram UF F) x)))
    i g (shiftPrefixNatBase i)).
  rewrite (flatMapTruncateValue
    (pullbackMatchingUntruncate F UF (matchingMap (pullbackDiagram UF F) x)) i g).
  rewrite (mapMatchingUntruncatedBoundaryValue F UF VF αF x i g).
  rewrite (finalUntruncateBoundaryValue p k F
    ((pullbackMap F UF VF αF).(mapCell) None x) i g).
  rewrite (partialBoundaryMapPath p F (S k) (phomEq FD shiftPrefixNatTop x) i g).
  cbn [f_equal].
  assert (stripUnits: forall (T: Type) (a b c d: T)
    (u: a = b) (v: b = c) (w: c = d),
    eq_refl • (eq_refl • (eq_refl • (u • (eq_refl • (v • (eq_refl • w))))))
      = u • (v • w)).
  { intros T a b c d u v w. now destruct u, v, w. }
  cbv beta iota zeta delta [matchingValue Reedy.UniversePolymorphic.matchingValue
    outputRepack matchingTruncateOutput
    matchingLawRepack pullbackMatchingUntruncate matchingMap Reedy.UniversePolymorphic.matchingMap
    projT1 projT2 mapNatural pullbackMap pullbackCell].
  lazymatch goal with
  | |- @eq (@eq ?T ?a ?d)
      (eq_refl • (eq_refl • (eq_refl • (?u • (eq_refl • (?v • (eq_refl • ?w))))))) ?rhs =>
      lazymatch type of u with @eq _ _ ?b =>
        lazymatch type of v with @eq _ _ ?c =>
          refine (@eq_trans (@eq T a d) _ (u • (v • w)) rhs
            (stripUnits T a b c d u v w) _)
        end
      end
  end.
  now reflexivity.
Defined.

Definition shiftPrefixBoundaryWord (i: Index p) (g: Word A (rank i) p):
  UF.(fhom) (a := None) (b := Some i) g ⨟ α.(ncomp) i =
  @idToHom (Op (νSemiShape A)) _ _ (eq_sym (Nat.add_succ_r p k))
    ⨟ VF.(fhom) (a := None) (b := Some i) g :=
  f_equal (fun w => UF.(fhom) (a := None) (b := Some i) g ⨟ w)
      (shiftPrefixNatBase i)
    • (αF.(nnat) (a := None) (b := Some i) g
      • f_equal (fun w => w ⨟ VF.(fhom) (a := None) (b := Some i) g)
          shiftPrefixNatTop).

Local Lemma diagramRelationChangeEnds {C: Category} {O: C.(CObj) -> HGpd}
  (D: PathDiagramData C O) {a b b' c: C.(CObj)}
  (v: C.(CHom) a b) (u U: C.(CHom) b c)
  (v' V': C.(CHom) a b') (u': C.(CHom) b' c)
  (eu: u = U) (ev': v' = V')
  (e: v ⨟ u = V' ⨟ u') (E: v ⨟ U = v' ⨟ u') (x: O a):
  phomEq D eu (D.(phom) v x)
    • (diagramRelation D v U v' u' E x
      • f_equal (D.(phom) u') (phomEq D ev' x)) =
    diagramRelation D v u V' u' e x.
Proof.
  destruct eu, ev'.
  destruct (@UIP (C.(CHom) a c) _ _ E e).
  now apply eq_trans_refl_l.
Defined.

Lemma shiftPrefixBoundaryValueRelation (x: F.(pfObj) (S p + k)) i g:
  f_equal (fun z => matchingValue z i g) (shiftPrefixBoundary x) =
  diagramRelation FD (UF.(fhom) (a := None) (b := Some i) g) (α.(ncomp) i)
    (@idToHom (Op (νSemiShape A)) _ _ (eq_sym (Nat.add_succ_r p k)))
    (VF.(fhom) (a := None) (b := Some i) g) (shiftPrefixBoundaryWord i g) x.
Proof.
  rewrite (shiftPrefixBoundaryValue x i g). unfold shiftPrefixBoundaryValues.
  lazymatch goal with |- _ = ?rhs =>
    change (phomEq FD (shiftPrefixNatBase i)
        (FD.(phom) (UF.(fhom) (a := None) (b := Some i) g) x)
      • (eq_sym (diagramRelation FD (αF.(ncomp) None)
          (VF.(fhom) (a := None) (b := Some i) g)
          (UF.(fhom) (a := None) (b := Some i) g) (αF.(ncomp) (Some i))
          (eq_sym (αF.(nnat) (a := None) (b := Some i) g)) x)
        • f_equal (FD.(phom) (VF.(fhom) (a := None) (b := Some i) g))
            (phomEq FD shiftPrefixNatTop x)) = rhs)
  end.
  rewrite diagramRelationReverse. now apply diagramRelationChangeEnds.
Defined.

End Boundary.

(** The partial matching split equivalence maps the boundary of a whole cell
    to the matching boundary of its shift. *)

Definition diagramFactorAlong {C: Category} {O: C.(CObj) -> HGpd}
  (D: PathDiagramData C O) {a b c: C.(CObj)}
  (s: C.(CHom) a b) (g: C.(CHom) b c) (t: C.(CHom) a c)
  (factor: s ⨟ g = t) (x: O a):
  D.(phom) g (D.(phom) s x) = D.(phom) t x :=
  D.(pcomp) s g x • phomEq D factor x.

Local Lemma diagramForkRelation {C: Category} {O: C.(CObj) -> HGpd}
  (D: PathDiagramData C O) {a b b' c: C.(CObj)}
  (v: C.(CHom) a b) (u: C.(CHom) b c)
  (v': C.(CHom) a b') (u': C.(CHom) b' c) (w: C.(CHom) a c)
  (e1: v ⨟ u = w) (e2: v' ⨟ u' = w)
  (E: v ⨟ u = v' ⨟ u') (x: O a):
  (D.(pcomp) v u x • phomEq D e1 x)
    • eq_sym (D.(pcomp) v' u' x • phomEq D e2 x) =
  diagramRelation D v u v' u' E x.
Proof.
  destruct e2.
  destruct (@UIP (C.(CHom) a c) _ _ e1 E).
  unfold diagramRelation, phomEq. cbn [f_equal].
  now apply eqTransAssoc.
Defined.

Definition splitBoundaryWord {A: HSet} {p: nat} (i: Index p)
  (g: Word A (rank i) p) (a: A):
  wcomp (keepToTop g) (topFaceWord i a) = wcomp (wskip a (wid p)) g :=
  keepTopFaceWord g a • eq_sym (skippedWord a g).

Definition shiftTopComponent {A: HSet} (p k: nat) a (i: Index p):
  (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _
    (shiftPrefixFunctorEq p k)).(ncomp) i ⨟ residualWord (rank i) (wgen k 0 a) =
  paddedWord k (topFaceWord i a) :=
  f_equal (fun β: NatTrans
    (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) k))
    (shiftPrefixFunctor A p k) => β.(ncomp) i) (shiftTopNatComp p k a).

Local Lemma readoutReversedComposite {T V: Type} (readout: T -> V)
  {x y z: T} (composition: z = y) (reindex: y = x)
  (p: readout z = readout y) (q: readout y = readout x)
  (flatValue: readout x = readout x) (flatRefl: flatValue = eq_refl)
  (compositionValue: f_equal readout composition = p)
  (reindexValue: f_equal readout reindex = q):
  flatValue • f_equal readout (eq_sym (composition • reindex)) = eq_sym (p • q).
Proof.
  rewrite flatRefl, fEqualSym, mapTrans, compositionValue, reindexValue.
  now apply eq_trans_refl_l.
Defined.

Lemma shiftPrefixTopFaceValue {A: HSet} (p k: nat)
  (F: PathDiagramFamily (Op (νSemiShape A))) a
  (b: MatchingObject (shiftDiagram (shiftedPrefix (S p) k F))) i g:
  f_equal (fun z => matchingValue z i g) (shiftPrefixTopFace p k F a b) =
  eq_sym (diagramFactorAlong (pathData _ _ F.(pfStr))
    ((@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _
      (shiftPrefixFunctorEq p k)).(ncomp) i)
    (residualWord (rank i) (wgen k 0 a)) (paddedWord k (topFaceWord i a))
    (shiftTopComponent p k a i) (matchingValue b i g)).
Proof.
  unfold shiftPrefixTopFace, diagramFactorAlong.
  lazymatch goal with
  | |- @eq _ (@f_equal ?T ?C ?readout _ _ (@eq_trans ?B ?x ?y ?z ?flat ?tail)) _ =>
    constr_eq T B;
    let ap := constr:(@eq_trans_map_distr B C x y z readout flat tail) in
    pose proof ap as apCompose
  end.
  (* Normalize the two readouts of the residual matching object. *)
  lazymatch goal with |- @eq ?E _ ?rhs =>
    lazymatch type of apCompose with @eq ?E' ?lhs ?mid =>
      let e := eval lazy beta iota zeta delta [matchingValue UniversePolymorphic.matchingValue] in E in
      let e' := eval lazy beta iota zeta delta [matchingValue UniversePolymorphic.matchingValue] in E' in
      lazymatch e with @eq ?V ?l ?r =>
        lazymatch e' with @eq ?V' ?l' ?r' =>
          constr_eq V V'; constr_eq l l';
          let normalize value := eval lazy beta iota zeta delta
            [residualMatching residualMap shiftPrefixBridge diagramIsoEquiv
             PullbackReindex.pathIso matchingPullbackDiagram matchingDiagramData
             pfStr pathData phom isoHom matchingValue UniversePolymorphic.matchingValue
             matchingComposite matchingAction mapMatching mapValues matchingCompEquiv
             compEquiv eqvFun qinvEquiv pullbackMap mapCell pullbackCell
             Datatypes.projT1 Datatypes.projT2] in value in
          let nr := normalize r in
          let nr' := normalize r' in
          constr_eq nr nr';
          refine (@eq_trans E' lhs mid rhs apCompose _)
        end
      end
    end
  end.
  lazymatch goal with
  | |- ?flat • f_equal ?readout (eq_sym (?composition • ?reindex)) = eq_sym (?u • ?v) =>
    refine (readoutReversedComposite readout composition reindex u v flat _ _ _)
  end.
  - now exact (topFaceFlattenValue p k F a b i g).
  - now exact (matchingCompositionValue p (Op (νSemiShape A)) F
    (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) k))
    (shiftPrefixFunctor A p (S k)) (shiftPrefixFunctor A p k)
    (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A)))
      _ _ (shiftPrefixFunctorEq p k))
    (residualNat p (wgen k 0 a))
    (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) k) F b) i g).
  - now exact (matchingActionArrowPath p (Op (νSemiShape A)) F
    (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) k))
    (shiftPrefixFunctor A p k) (shiftTopNatComp p k a)
    (matchingCompEquiv (shiftFunctor A p) (shiftPrefixFunctor A (S p) k) F b)
    i g (shiftTopComponent p k a i)).
Defined.

Lemma boundaryNaturalValueRelation {A: HSet} (p: nat)
  (F: PathDiagramFamily (Op (νSemiShape A))) {k l: nat} (u: Word A k l)
  (x: F.(pfObj) (p + l)) (i: Index p) g:
  f_equal (fun z => matchingValue z i g) (boundaryNatural p F u x) =
  diagramRelation (pathData _ _ F.(pfStr))
    (paddedWord l g) (residualWord (rank i) u)
    (residualWord p u) (paddedWord k g) (paddedResidual g u) x.
Proof.
  rewrite (boundaryNaturalValue p F u x i g).
  lazymatch goal with |- _ = ?rhs =>
    change (eq_sym (diagramRelation (pathData _ _ F.(pfStr))
      (residualWord p u) (paddedWord k g) (paddedWord l g) (residualWord (rank i) u)
      (eq_sym (paddedResidual g u)) x) = rhs)
  end.
  now rewrite diagramRelationReverse, eq_sym_involutive.
Defined.

Lemma diagramIsoCubeAlong {C: Category} (F: PathDiagramFamily C)
  {a0 a1 b0 b1 c0 c1: C.(CObj)}
  (e0: a0 = b0) (e1: a1 = b1)
  (s0: C.(CHom) a0 b0) (s1: C.(CHom) a1 b1)
  (s0Id: s0 = idToHom e0) (s1Id: s1 = idToHom e1)
  (f: C.(CHom) a0 a1) (g: C.(CHom) b0 b1) (h: C.(CHom) c0 c1)
  (t0: C.(CHom) a0 c0) (t1: C.(CHom) a1 c1)
  (z0: C.(CHom) b0 c0) (z1: C.(CHom) b1 c1)
  (reindex: f ⨟ s1 = s0 ⨟ g)
  (factor0: s0 ⨟ z0 = t0) (factor1: s1 ⨟ z1 = t1)
  (raw: f ⨟ t1 = t0 ⨟ h) (normalized: g ⨟ z1 = z0 ⨟ h)
  (x: F.(pfObj) a0):
  let D := pathData _ _ F.(pfStr) in
  f_equal (D.(phom) z1) (diagramRelation D f s1 s0 g reindex x)
    • (diagramRelation D g z1 z0 h normalized (D.(phom) s0 x)
      • f_equal (D.(phom) h) (diagramFactorAlong D s0 z0 t0 factor0 x)) =
  diagramFactorAlong D s1 z1 t1 factor1 (D.(phom) f x)
    • diagramRelation D f t1 t0 h raw x.
Proof.
  subst s0 s1.
  now exact (diagramIsoCube F e0 e1 f g h t0 t1 z0 z1
    reindex factor0 factor1 raw normalized x).
Defined.

Local Lemma removeCubeFactor {T: Type} {a b c d e: T}
  (p: a = b) (q: b = c) (r: c = d) (s: a = e) (t: e = d)
  (cube: p • (q • r) = s • t): p • q = (s • t) • eq_sym r.
Proof. now destruct r. Defined.

Section WholeBoundary.
Context {A: HSet} (p k: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation FD := (pathData _ _ F.(pfStr)).
Local Abbreviation Q := (MatchingPartialPresentation p F).
Local Abbreviation fullPrefix := (shiftPrefixFunctor A (S (S p)) k).
Local Abbreviation α :=
  (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _
    (shiftPrefixFunctorEq p k)).
Local Abbreviation wholeShift :=
  (@idToHom (Op (νSemiShape A)) _ _ (eq_sym (Nat.add_succ_r p k))).

Definition wholeBoundaryTopWord (a: A):
  wholeShift ⨟ residualWord p (wgen k 0 a) = paddedWord k (wskip a (wid p)) :=
  eq_sym (f_equal
    (fun w: Word A (p + S k) (S p + k) => wcomp w (residualWord p (wgen k 0 a)))
    (shiftPrefixNatTop p k))
    • f_equal (fun β: NatTrans
        (compFunctor (shiftFunctor A (S p)) (shiftPrefixFunctor A (S (S p)) k))
        (shiftPrefixFunctor A (S p) k) => β.(ncomp) None)
        (shiftTopNatComp (S p) k a).

Definition wholeBoundaryTop (x: F.(pfObj) (S p + k)) (a: A):
  ((matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x)).2 a).1 =
  FD.(phom) (residualWord p (wgen k 0 a)) (shiftPrefixCell p k F x) :=
  eq_sym (diagramFactorAlong FD wholeShift (residualWord p (wgen k 0 a))
    (paddedWord k (wskip a (wid p))) (wholeBoundaryTopWord a) x).

Definition wholeBoundaryPaddedWord (i: Index p) (g: Word A (rank i) p) (a: A):
  wcomp (paddedWord k (keepToTop g)) (paddedWord k (topFaceWord i a)) =
    wcomp (paddedWord k (wskip a (wid p))) (paddedWord k g) :=
  functorRelation fullPrefix
    (i := None) (j := Some (raiseIndex i)) (j' := Some None) (k := Some (Some i))
    (keepToTop g) (topFaceWord i a) (wskip a (wid p)) g (splitBoundaryWord i g a).

Lemma wholeBoundaryAttachmentValue (x: F.(pfObj) (S p + k)) a i g:
  f_equal (fun z => matchingValue z i g)
    ((matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x)).2 a).2 =
  diagramFactorAlong FD (α.(ncomp) i) (residualWord (rank i) (wgen k 0 a))
    (paddedWord k (topFaceWord i a)) (shiftTopComponent p k a i)
    (FD.(phom) (paddedWord k (keepToTop g)) x)
  • diagramRelation FD (paddedWord k (keepToTop g)) (paddedWord k (topFaceWord i a))
      (paddedWord k (wskip a (wid p))) (paddedWord k g) (wholeBoundaryPaddedWord i g a) x.
Proof.
  lazymatch goal with |- @eq ?E (f_equal ?rd ?pth) ?rhs =>
    let rd' := eval lazy beta iota zeta delta [Pseudofunctor.psObj
      PseudofunctorOps.structureMapPseudofunctor
      LocallyDiscrete.locallyDiscreteFunctor BicategoryEq.f2obj
      residualFunctor fobj] in rd in
    change (@eq E (f_equal rd' pth) rhs)
  end.
  cbn [matchingPartialSplitEquiv compEquiv matchingStepBridge sigTEquiv
    sigTEquivSnd sigTEquivFst piEquiv matchingSplitEquiv qinvEquiv eqvFun
    MatchingPartialSplit.prependMatchingPath projT1 projT2].
  lazymatch goal with |- @eq ?E ?lhs ?rhs =>
    lazymatch rhs with @eq_trans _ _ _ _ ?r1 ?r2 =>
      let T1 := type of r1 in let T2 := type of r2 in
      lazymatch T1 with @eq ?B ?s ?m =>
        lazymatch T2 with @eq _ _ ?t => change (@eq (@eq B s t) lhs rhs) end
      end
    end
  end.
  (* The split path ends at a matching map, also expressed as a partial boundary. *)
  lazymatch goal with
  | |- @eq _ (@f_equal ?T ?V ?readout _ _ (@eq_trans ?B ?x ?y ?z ?first ?tail)) _ =>
    let Tn := eval lazy beta iota zeta delta [shiftedPrefix] in T in
    let Bn := eval lazy beta iota zeta delta [shiftedPrefix] in B in
    constr_eq Tn Bn;
    let FT := type of first in
    let TT0 := type of tail in
    let TT := eval lazy beta iota zeta delta [hgpdOfHSet hpaths GDom HSet.Dom] in TT0 in
    lazymatch FT with @eq ?B1 ?x1 ?y1 =>
      lazymatch TT with @eq _ ?y2 ?z2 =>
        constr_eq B B1;
        constr_eq x x1; constr_eq y y1;
        let zn := eval lazy beta iota zeta delta [partialBoundary] in z in
        lazymatch zn with @matchingMap ?a1 ?n1 ?d1 _ =>
          lazymatch z2 with @matchingMap ?a2 ?n2 ?d2 _ =>
            constr_eq a1 a2; constr_eq n1 n2; constr_eq d1 d2
          end
        end;
        let yn := eval lazy beta iota zeta delta [splitMatching projT1 projT2] in y in
        let y2n := eval lazy beta iota zeta delta [splitMatching projT1 projT2] in y2 in
        constr_eq yn y2n
      end
    end;
    pose proof (@eq_trans_map_distr B V x y z readout first tail) as prependReadout
  end.
  refine (prependReadout • _).
  lazymatch goal with |- context [f_equal ?rd (eq_sym ?e)] =>
  rewrite (fEqualSym rd e)
  end.
  lazymatch goal with |- context [shiftPrefixTopFace ?pp ?kk ?FF ?aa ?bb] =>
  rewrite (shiftPrefixTopFaceValue pp kk FF aa bb i g)
  end.
  rewrite eq_sym_involutive.
  lazymatch goal with |- context [splitMatching ?D ?m] =>
    rewrite (splitMatchingPathValue D m a i g)
  end.
  lazymatch goal with
  | |- context [matchingValue (splitMatching ?D ?m).1 ?j ?w] =>
    change (matchingValue (splitMatching D m).1 j w)
      with (matchingValue m (raiseIndex j) (keepToTop w))
  end.
  change
  (matchingValue (partialBoundary (S p) F k x) (raiseIndex i) (keepToTop g))
  with (FD.(phom) (paddedWord k (keepToTop g)) x).
  apply transCongL.
  unfold mixedComparisonValue, skippedValueComparison.
  lazymatch goal with |- context [matchingPath ?mm _ _] =>
  let mm' := eval lazy beta iota zeta delta [partialBoundary] in mm in
  lazymatch mm' with @matchingMap _ _ ?DD ?xx =>
    pose proof (diagramForkRelation (diagramData DD)
      (a := None) (b := Some (raiseIndex i)) (b' := Some None)
      (c := Some (Some i))
      (keepToTop g) (topFaceWord i a) (wskip a (wid p)) g (wskip a g)
      (keepTopFaceWord g a) (skippedWord a g) (splitBoundaryWord i g a) xx)
      as hfork
  end
  end.
  refine (hfork • _).
  now exact (pullbackDiagramRelation fullPrefix F
  (i := None) (j := Some (raiseIndex i)) (j' := Some None) (k := Some (Some i))
  (keepToTop g) (topFaceWord i a) (wskip a (wid p)) g
  (splitBoundaryWord i g a) (wholeBoundaryPaddedWord i g a) x).
Defined.

Lemma wholeBoundaryAttachment (x: F.(pfObj) (S p + k)) a:
  f_equal (residualMatching p F (wgen k 0 a)) (shiftPrefixBoundary p k F x)
    • boundaryNatural p F (wgen k 0 a) (shiftPrefixCell p k F x) =
  ((matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x)).2 a).2
    • f_equal (partialBoundary p F k) (wholeBoundaryTop x a).
Proof.
  apply (matchingPathExt (shiftedPrefix p k F)); intros i g.
  lazymatch goal with |- @eq _ (f_equal ?rd (?u • ?v)) _ =>
    rewrite (mapTrans rd u v)
  end.
  lazymatch goal with |- @eq _ _ (f_equal ?rd (?u • ?v)) =>
    rewrite (mapTrans rd u v)
  end.
  rewrite (residualMatchingMapPath p F (wgen k 0 a)
    (shiftPrefixBoundary p k F x) i g).
  rewrite (shiftPrefixBoundaryValueRelation
    p k F x i g).
  rewrite (boundaryNaturalValueRelation p F (wgen k 0 a)
    (shiftPrefixCell p k F x) i g).
  rewrite (wholeBoundaryAttachmentValue x a i g).
  rewrite (partialBoundaryMapPath p F k (wholeBoundaryTop x a) i g).
  unfold wholeBoundaryTop. rewrite fEqualSym.
  apply removeCubeFactor.
  now exact (diagramIsoCubeAlong F (eq_sym (Nat.add_succ_r p k))
    (f_equal (fun U: Functor (PrefixCategory A p) (Op (νSemiShape A)) =>
      U.(fobj) i) (shiftPrefixFunctorEq p k))
    wholeShift (α.(ncomp) i) eq_refl (natComponent (shiftPrefixFunctorEq p k) i)
    (paddedWord k (keepToTop g)) (paddedWord (S k) g) (paddedWord k g)
    (paddedWord k (wskip a (wid p))) (paddedWord k (topFaceWord i a))
    (residualWord p (wgen k 0 a)) (residualWord (rank i) (wgen k 0 a))
    (shiftPrefixBoundaryWord p k i g)
    (wholeBoundaryTopWord a) (shiftTopComponent p k a i)
    (wholeBoundaryPaddedWord i g a) (paddedResidual g (wgen k 0 a)) x).
Defined.

(** Check the square in the attachment's projection type once, so the
    boundary path and its readout lemmas use exactly the same proof. *)
Local Definition wholeBoundarySquare (x: F.(pfObj) (S p + k)) a:
  f_equal (residualMatching p F (wgen k 0 a)) (shiftPrefixBoundary p k F x)
  • ((matchingStepBoundary p F k (shiftPrefixCell p k F x)).2 a).2 =
  ((matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x)).2 a).2
  • f_equal (partialBoundary p F k) (wholeBoundaryTop x a).
Proof.
  cbn [matchingStepBoundary GpdCone.coneBoundary projT1 projT2].
  exact_no_check (wholeBoundaryAttachment x a).
Defined.

Definition wholeBoundary (x: F.(pfObj) (S p + k)):
  matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x) =
    matchingStepBoundary p F k (shiftPrefixCell p k F x).
Proof.
  simple refine (@attachmentEq A
    (MatchingObject (shiftedPrefix p (S k) F)) ((F.(pfObj) (p + k)).(GDom))
    (MatchingObject (shiftedPrefix p k F))
    (fun a => residualMatching p F (wgen k 0 a)) (partialBoundary p F k)
    (matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x))
    (matchingStepBoundary p F k (shiftPrefixCell p k F x)) _ _ _).
  - now exact (shiftPrefixBoundary p k F x).
  - now exact (wholeBoundaryTop x).
  - now exact (wholeBoundarySquare x).
Defined.

Lemma wholeBoundaryBase (x: F.(pfObj) (S p + k)):
  f_equal (fun z: MatchingStep p F k => z.1) (wholeBoundary x) =
    shiftPrefixBoundary p k F x.
Proof.
  now exact (attachmentEqBase (fun a => residualMatching p F (wgen k 0 a))
    (partialBoundary p F k)
    (matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x))
    (matchingStepBoundary p F k (shiftPrefixCell p k F x))
    (shiftPrefixBoundary p k F x) (wholeBoundaryTop x)
    (wholeBoundarySquare x)).
Defined.

Lemma wholeBoundaryCell (x: F.(pfObj) (S p + k)) a:
  f_equal (fun z: MatchingStep p F k => (z.2 a).1) (wholeBoundary x) =
    wholeBoundaryTop x a.
Proof.
  now exact (attachmentEqTop (fun a => residualMatching p F (wgen k 0 a))
    (partialBoundary p F k)
    (matchingPartialSplitEquiv p F k (partialBoundary (S p) F k x))
    (matchingStepBoundary p F k (shiftPrefixCell p k F x))
    (shiftPrefixBoundary p k F x) (wholeBoundaryTop x)
    (wholeBoundarySquare x) a).
Defined.

End WholeBoundary.

(** The whole-cell boundary comparison is compatible with the faces of the
    partial matching split. *)

Lemma boundaryNaturalityValueRelation {A: HSet} (p: nat)
  (F: PathDiagramFamily (Op (νSemiShape A))) {k l: nat} (u: Word A k l)
  (x: F.(pfObj) (p + l)) (i: Index p) (g: Word A (rank i) p):
  f_equal (fun z: MatchingObject (shiftedPrefix p k F) => matchingValue z i g) (boundaryNaturality p F u x) =
  diagramRelation (pathData _ _ F.(pfStr))
    (residualWord p u) (paddedWord k g) (paddedWord l g) (residualWord (rank i) u)
    (eq_sym (paddedResidual g u)) x.
Proof.
  unfold boundaryNaturality.
  rewrite fEqualSym, boundaryNaturalValueRelation.
  now exact (diagramRelationReverse _ _ _ _ _ _ _).
Defined.

Section Modification.
Context {A: HSet} (p: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation FD := (pathData _ _ F.(pfStr)).
Local Abbreviation MD := (matchingPullbackDiagram (A := A) p (Op (νSemiShape A)) F).
Local Abbreviation P := (MatchingPartialPresentation (S p) F).
Local Abbreviation Q := (MatchingStepPresentation p F).
Local Abbreviation C := (ofPsfTot A (wholeCellDiagram p F)).
Local Abbreviation D := (ofPsfTot A (wholeCellDiagram (S p) F)).
Local Abbreviation α k :=
  (@idToHom (functorCategory (PrefixCategory A p) (Op (νSemiShape A))) _ _
    (shiftPrefixFunctorEq (A := A) p k)).
Local Abbreviation wholeShift k :=
  (@idToHom (Op (νSemiShape A)) _ _ (eq_sym (Nat.add_succ_r p k))).

Definition wholeShiftFaceWord k q (Hq: q <= k) a:
  wcomp (residualWord (S p) (wgen k q a)) (wholeShift k) =
    wcomp (wholeShift (S k)) (residualWord p (wgen (S k) (S q) a)) :=
  (wholeCellShiftNat A p).(nnat) (wgen k q a)
    • f_equal (fun w: Word A (S k) (S (S k)) =>
        wcomp (wholeShift (S k)) (residualWord p w))
        (residualOneGen k q Hq a).

Definition componentShiftFaceWord k q (Hq: q <= k) a (i: Index p):
  wcomp (residualWord (rank (raiseIndex i)) (wgen k q a)) ((α k).(ncomp) i) =
    wcomp ((α (S k)).(ncomp) i) (residualWord (rank i) (wgen (S k) (S q) a)) :=
  f_equal (fun β: NatTrans
    (compFunctor (shiftFunctor A p) (shiftPrefixFunctor A (S p) (S k)))
    (shiftPrefixFunctor A p (S k)) => β.(ncomp) i)
    (shiftPrefixResidualFace p k q Hq a).

Lemma splitBaseMapPathValue k {b c: P.(G0) k} (e: b = c)
  (i: Index p) (g: Word A (rank i) p):
  f_equal (fun z: MatchingObject (shiftedPrefix p (S k) F) => matchingValue z i g) (f_equal (splitBaseMap p F k) e) =
  f_equal (FD.(phom) ((α k).(ncomp) i))
    (f_equal (fun z: P.(G0) k => matchingValue z (raiseIndex i) (keepToTop g)) e).
Proof. now destruct e. Defined.

Lemma splitBaseFaceValue k q (Hq: q <= k) a (m: P.(G0) (S k))
  (i: Index p) (g: Word A (rank i) p):
  f_equal (fun z: MatchingObject (shiftedPrefix p (S k) F) => matchingValue z i g) (splitBaseFace p F k q Hq a m) =
  diagramRelation FD (residualWord (rank (raiseIndex i)) (wgen k q a))
    ((α k).(ncomp) i) ((α (S k)).(ncomp) i)
    (residualWord (rank i) (wgen (S k) (S q) a))
    (componentShiftFaceWord k q Hq a i)
    (matchingValue m (raiseIndex i) (keepToTop g)).
Proof.
  unfold splitBaseFace.
  lazymatch goal with
  | |- @eq _ (@f_equal ?T ?V ?readout _ _ (@eq_trans _ ?x ?y ?z ?u ?v)) _ =>
      pose proof (@mapTrans T V readout x y z u v) as compositeReadout
  end.
  lazymatch goal with
  | |- @eq ?P ?lhs ?rhs =>
    lazymatch type of compositeReadout with
    | @eq _ _ ?mid => simple refine (@eq_trans P lhs ltac:(exact_no_check mid) rhs _ _)
    end
  end.
  1: exact_no_check compositeReadout.
  rewrite matchingActionMapPath.
  pose proof (keptResidualFaceValue p F k q Hq a m i g) as kept.
  lazymatch goal with
  | |- @eq ?P (@eq_trans ?T ?x0 ?x1 ?x2 (@f_equal ?X ?Y ?act ?a ?b _) ?tail) _ =>
    lazymatch type of kept with @eq ?Q _ _ =>
      pose (liftKept := (fun e: Q =>
        @eq_trans T x0 x1 x2 (@f_equal X Y act a b ltac:(exact_no_check e)) tail))
    end
  end.
  pose proof (f_equal liftKept kept) as keptComposite.
  lazymatch goal with
  | |- @eq ?P ?lhs ?rhs =>
    lazymatch type of keptComposite with
    | @eq _ _ ?mid =>
      simple refine (@eq_trans P ltac:(exact_no_check lhs)
        ltac:(exact_no_check mid) ltac:(exact_no_check rhs) _ _)
    end
  end.
  1: exact_no_check keptComposite.
  cbn [liftKept f_equal].
  unfold liftKept. cbn [f_equal].
  lazymatch goal with
  | |- @eq ?P ?lhs ?rhs =>
    lazymatch lhs with
    | @eq_trans ?T ?x _ ?z _ ?tail =>
      let unit := constr:(@eq_trans_refl_l T x z tail) in
      simple refine (@eq_trans P ltac:(exact_no_check lhs)
        ltac:(exact_no_check tail) ltac:(exact_no_check rhs) _ _);
      [exact_no_check unit | ]
    end
  end.
  pose proof (residualShiftFaceRelation MD (shiftedResidualFunctor A p)
    (residualFunctor A p) (shiftPrefixResidualTransformation A p)
    k q Hq a (keptResidualMap p F (S k) m) (shiftPrefixResidualFace p k q Hq a)) as face.
  pose proof (matchingRelationValue p (Op (νSemiShape A)) F _ _ _ _
    (shiftPrefixResidualFace p k q Hq a) (keptResidualMap p F (S k) m)
    i g (componentShiftFaceWord k q Hq a i)) as mappedFace.
  lazymatch goal with
  | |- @eq _ (@f_equal ?X ?Y ?readout ?x ?y _) _ =>
    lazymatch type of face with @eq ?Q _ _ =>
      pose (liftFace := (fun e: Q => @f_equal X Y readout x y ltac:(exact_no_check e)))
    end
  end.
  pose proof (f_equal liftFace face) as faceReadout.
  lazymatch goal with
  | |- @eq ?P ?lhs ?rhs =>
    lazymatch type of faceReadout with
    | @eq _ _ ?mid => simple refine (@eq_trans P ltac:(exact_no_check lhs)
        ltac:(exact_no_check mid) ltac:(exact_no_check rhs) _ _)
    end
  end.
  - exact_no_check faceReadout.
  - exact_no_check mappedFace.
Defined.

(** Compose in the shifted-prefix carrier so the base paths share the
    same endpoints before comparing their values. *)
Local Definition wholeBoundaryBaseLeft k q (Hq: q <= k) (a: A) (x: D.(G0) (S k)) :=
  shiftPrefixBoundary p k F (D.(GFace) k q Hq a x)
    • (f_equal (partialBoundary p F (S k)) (shiftCellFace p F k q Hq a x)
      • boundaryNaturality p F (wgen (S k) (S q) a) (shiftPrefixCell p (S k) F x)).

Local Definition wholeBoundaryBaseEdge k q (Hq: q <= k) (a: A) (x: D.(G0) (S k)):
  @eq (MatchingObject (shiftedPrefix p (S k) F))
    (splitBaseMap p F k
      (residualMatching (S p) F (wgen k q a) (partialBoundary (S p) F (S k) x)))
    (residualMatching p F (wgen (S k) (S q) a)
      (shiftPrefixBridge p (S k) F
        (keepMatching (shiftedPrefix (S p) (S k) F) (partialBoundary (S p) F (S k) x)))).
Proof.
  exact_no_check (splitBaseFace p F k q Hq a (partialBoundary (S p) F (S k) x)).
Defined.

Local Definition wholeBoundaryBaseHead k q (Hq: q <= k) (a: A) (x: D.(G0) (S k)):
  @eq (MatchingObject (shiftedPrefix p (S k) F))
    (shiftPrefixBridge p k F (keepMatching (shiftedPrefix (S p) k F)
      (partialBoundary (S p) F k (D.(GFace) k q Hq a x))))
    (splitBaseMap p F k
      (residualMatching (S p) F (wgen k q a) (partialBoundary (S p) F (S k) x))).
Proof.
  exact_no_check (f_equal (splitBaseMap p F k) (boundaryNaturality (S p) F (wgen k q a) x)).
Defined.

Local Lemma wholeBoundaryBaseHeadValue k q (Hq: q <= k) a (x: D.(G0) (S k)) i g:
  f_equal (fun z: MatchingObject (shiftedPrefix p (S k) F) => matchingValue z i g)
    (wholeBoundaryBaseHead k q Hq a x) =
  f_equal (FD.(phom) ((α k).(ncomp) i))
    (f_equal (fun z: P.(G0) k => matchingValue z (raiseIndex i) (keepToTop g))
      (boundaryNaturality (S p) F (wgen k q a) x)).
Proof.
  exact_no_check (@splitBaseMapPathValue k _ _ (boundaryNaturality (S p) F (wgen k q a) x) i g).
Defined.

Local Definition wholeBoundaryBaseRight k q (Hq: q <= k) (a: A) (x: D.(G0) (S k)) :=
  wholeBoundaryBaseHead k q Hq a x
    • (wholeBoundaryBaseEdge k q Hq a x
      • f_equal (residualMatching p F (wgen (S k) (S q) a))
          (shiftPrefixBoundary p (S k) F x)).

Lemma wholeBoundaryBaseModification k q (Hq: q <= k) (a: A) (x: D.(G0) (S k)):
  wholeBoundaryBaseLeft k q Hq a x = wholeBoundaryBaseRight k q Hq a x.
Proof.
  unfold wholeBoundaryBaseLeft, wholeBoundaryBaseRight.
  apply (matchingPathExt (shiftedPrefix p (S k) F)); intros i g.
  rewrite 4 eq_trans_map_distr.
  rewrite (partialBoundaryMapPath p F (S k) (shiftCellFace p F k q Hq a x) i g).
  rewrite (wholeBoundaryBaseHeadValue k q Hq a x i g).
  assert (edgeReadout:
    f_equal (fun z: MatchingObject (shiftedPrefix p (S k) F) => matchingValue z i g)
      (wholeBoundaryBaseEdge k q Hq a x) =
    diagramRelation FD (residualWord (rank (raiseIndex i)) (wgen k q a))
      ((α k).(ncomp) i) ((α (S k)).(ncomp) i)
      (residualWord (rank i) (wgen (S k) (S q) a))
      (componentShiftFaceWord k q Hq a i)
      (matchingValue (partialBoundary (S p) F (S k) x) (raiseIndex i) (keepToTop g))).
  { exact_no_check (splitBaseFaceValue k q Hq a (partialBoundary (S p) F (S k) x) i g). }
  rewrite edgeReadout.
  rewrite (residualMatchingMapPath p F (wgen (S k) (S q) a)
    (shiftPrefixBoundary p (S k) F x) i g).
  rewrite (shiftPrefixBoundaryValueRelation
    p (S k) F x i g).
  rewrite (shiftPrefixBoundaryValueRelation
    p k F (D.(GFace) k q Hq a x) i g).
  rewrite (boundaryNaturalityValueRelation p F (wgen (S k) (S q) a)
    (shiftPrefixCell p (S k) F x) i g).
  rewrite (boundaryNaturalityValueRelation (S p) F (wgen k q a) x
    (raiseIndex i) (keepToTop g)).
  rewrite (shiftCellFaceRelation p F k q Hq a x (wholeShiftFaceWord k q Hq a)).
  now exact (diagramBoundaryCubeAlong F
    (eq_sym (Nat.add_succ_r p (S k))) (eq_sym (Nat.add_succ_r p k))
    (f_equal (fun U: Functor (PrefixCategory A p) (Op (νSemiShape A)) => U.(fobj) i) (shiftPrefixFunctorEq (A := A) p (S k)))
    (f_equal (fun U: Functor (PrefixCategory A p) (Op (νSemiShape A)) => U.(fobj) i) (shiftPrefixFunctorEq (A := A) p k))
    (wholeShift (S k)) (wholeShift k) ((α (S k)).(ncomp) i) ((α k).(ncomp) i)
    eq_refl eq_refl (natComponent (shiftPrefixFunctorEq (A := A) p (S k)) i)
    (natComponent (shiftPrefixFunctorEq (A := A) p k) i)
    (residualWord (S p) (wgen k q a)) (residualWord p (wgen (S k) (S q) a))
    (residualWord (rank (raiseIndex i)) (wgen k q a))
    (residualWord (rank i) (wgen (S k) (S q) a))
    (paddedWord (S k) (keepToTop g)) (paddedWord k (keepToTop g))
    (paddedWord (S (S k)) g) (paddedWord (S k) g)
    (wholeShiftFaceWord k q Hq a) (componentShiftFaceWord k q Hq a i)
    (shiftPrefixBoundaryWord p (S k) i g)
    (shiftPrefixBoundaryWord p k i g)
    (eq_sym (paddedResidual (keepToTop g) (wgen k q a)))
    (eq_sym (paddedResidual g (wgen (S k) (S q) a))) x).
Defined.

Definition wholeMixedWord k q (Hq: q <= k) a c:
  wcomp (residualWord p (wgen (S k) (S q) a)) (residualWord p (wgen k 0 c)) =
    wcomp (residualWord p (wgen (S k) 0 c)) (residualWord p (wgen k q a)) :=
  f_equal (fun β: NatTrans (shiftPrefixFunctor A (S p) (S (S k)))
    (shiftPrefixFunctor A (S p) k) => β.(ncomp) (None: Index (S p)))
    (residualNatExchange (A := A) (S p) k q Hq a c).

Lemma wholeCellMixedReverse k q (Hq: q <= k) a c (x: C.(G0) (S (S k))):
  eq_sym (C.(GFaceCoh) k q Hq 0 leR_O a c x) =
  diagramRelation FD (residualWord p (wgen (S k) (S q) a))
    (residualWord p (wgen k 0 c)) (residualWord p (wgen (S k) 0 c))
    (residualWord p (wgen k q a)) (wholeMixedWord k q Hq a c) x.
Proof.
  lazymatch goal with |- _ = ?rhs =>
    change (eq_sym (diagramRelation (pathData _ _ (wholeCellDiagram p F).(pfStr))
      (wgen (S k) 0 c) (wgen k q a) (wgen (S k) (S q) a) (wgen k 0 c)
      (wgenExchange k q Hq 0 leR_O a c) x) = rhs)
  end.
  rewrite (pullbackDiagramRelation (wholeCellFunctor A p) F
    (wgen (S k) 0 c) (wgen k q a) (wgen (S k) (S q) a) (wgen k 0 c)
    (wgenExchange k q Hq 0 leR_O a c) (eq_sym (wholeMixedWord k q Hq a c)) x).
  refine (diagramRelationReverse _ _ _ _ _ _ _ • _).
  now rewrite eq_sym_involutive.
Defined.

Local Lemma removeBothCubeFactors {T: Type} {a b c d e: T}
  (u: a = b) (v: b = c) (r: c = d) (s: a = e) (t: e = d)
  (cube: u • (v • r) = s • t): eq_sym s • (u • v) = t • eq_sym r.
Proof.
  destruct s, r. cbn in cube |- *.
  rewrite eq_trans_refl_l in cube |- *. now exact cube.
Defined.

Lemma wholeBoundaryCellModification k q (Hq: q <= k) a
  (x: D.(G0) (S k)) c:
  wholeBoundaryTop p k F (D.(GFace) k q Hq a x) c
    • (f_equal (C.(GFace) k 0 leR_O c) (shiftCellFace p F k q Hq a x)
      • eq_sym (C.(GFaceCoh) k q Hq 0 leR_O a c (shiftPrefixCell p (S k) F x))) =
  f_equal (fun z: P.(G0) k => matchingValue z None (wskip c (wid p)))
      (boundaryNaturality (S p) F (wgen k q a) x)
    • f_equal (C.(GFace) k q Hq a) (wholeBoundaryTop p (S k) F x c).
Proof.
  unfold wholeBoundaryTop.
  rewrite fEqualSym, boundaryNaturalityValueRelation,
    (shiftCellFaceRelation p F k q Hq a x (wholeShiftFaceWord k q Hq a)),
    wholeCellMixedReverse.
  apply removeBothCubeFactors.
  now exact (diagramIsoCubeAlong F (eq_sym (Nat.add_succ_r p (S k)))
    (eq_sym (Nat.add_succ_r p k)) (wholeShift (S k)) (wholeShift k) eq_refl eq_refl
    (residualWord (S p) (wgen k q a)) (residualWord p (wgen (S k) (S q) a))
    (residualWord p (wgen k q a))
    (paddedWord (S k) (wskip c (wid p))) (paddedWord k (wskip c (wid p)))
    (residualWord p (wgen (S k) 0 c)) (residualWord p (wgen k 0 c))
    (wholeShiftFaceWord k q Hq a)
    (wholeBoundaryTopWord p (S k) c) (wholeBoundaryTopWord p k c)
    (eq_sym (paddedResidual (wskip c (wid p)) (wgen k q a)))
    (wholeMixedWord k q Hq a c) x).
Defined.

Local Lemma stepBoundaryBaseAp k {x y: C.(G0) (S k)} (e: x = y):
  f_equal (fun z: MatchingStep p F k => z.1)
    (f_equal (matchingStepBoundary p F k) e) =
  f_equal (partialBoundary p F (S k)) e.
Proof. now destruct e. Defined.

Local Lemma stepBoundaryCellAp k {x y: C.(G0) (S k)} (e: x = y) c:
  f_equal (fun z: MatchingStep p F k => (z.2 c).1)
    (f_equal (matchingStepBoundary p F k) e) =
  f_equal (C.(GFace) k 0 leR_O c) e.
Proof. now destruct e. Defined.

Local Lemma stepFaceBaseAp k q (Hq: q <= k) a {x y: Q.(G0) (S k)} (e: x = y):
  f_equal (fun z: MatchingStep p F k => z.1) (f_equal (Q.(GFace) k q Hq a) e) =
  f_equal (residualMatching p F (wgen (S k) (S q) a))
    (f_equal (fun z: MatchingStep p F (S k) => z.1) e).
Proof. now destruct e. Defined.

Local Lemma stepFaceCellAp k q (Hq: q <= k) a {x y: Q.(G0) (S k)} (e: x = y) c:
  f_equal (fun z: MatchingStep p F k => (z.2 c).1) (f_equal (Q.(GFace) k q Hq a) e) =
  f_equal (C.(GFace) k q Hq a)
    (f_equal (fun z: MatchingStep p F (S k) => (z.2 c).1) e).
Proof. now destruct e. Defined.

(** This square compares the chosen boundary path with both chosen face
    paths, for every whole cell. *)
Import LocallyDiscrete LocallyDiscretePseudofunctor PseudofunctorOps.

(** Assemble the boundary routes using the carriers of their chosen paths. *)
Local Opaque matchingPartialSplitEquiv matchingStepBridge mapMatching pullbackMap.

Local Definition residualSplitFace k q (Hq: q <= k) a
  (m: MatchingObject (shiftedPrefix (S p) (S k) F)):
  matchingPartialSplitEquiv p F k (residualMatching (S p) F (wgen k q a) m) =
    Q.(GFace) k q Hq a (matchingPartialSplitEquiv p F (S k) m).

Proof.

pose proof (matchingPartialSplitFace p F k q Hq a m) as cell.

lazymatch type of cell with @eq ?T (@eqvFun _ _ ?fn (?op ?m)) ?rhs =>
    lazymatch goal with |- @eq ?S (@eqvFun _ _ ?fn' (?op' ?n)) ?rhs' =>
      constr_eq T S; constr_eq fn fn'; constr_eq m n; constr_eq rhs rhs';
      let old := eval cbn [MatchingPartialPresentation ofPsfTot ofPsf ofPsfFace
        GFace MatchingPartialDiagram pullbackDiagram
        contractPseudofunctor composePseudofunctor structureMapPseudofunctor
        expandPseudofunctor pfStr psStr contractPsf contractData pathData phom psData
        composePsfData psfData expandPsf expandData structureMapData locallyDiscreteFunctor
        f2hom residualFunctor fhom matchingPullbackDiagram matchingDiagramData] in (op m) in
      let new := eval cbn [residualMatching residualMap] in (op' n) in
      unify old new
    end
  end.

now exact cell.

Defined.

Local Definition rightHead k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  f_equal (matchingPartialSplitEquiv p F k) (boundaryNaturality (S p) F (wgen k q a) x).

Local Definition firstTwo k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  rightHead k q Hq a x • residualSplitFace k q Hq a (partialBoundary (S p) F (S k) x).

Local Definition wb k (x: F.(pfObj) (S p + k)) := wholeBoundary p k F x.

Local Opaque wb.

Local Definition rightRoute k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  ltac:(let u := constr:(firstTwo k q Hq a x) in
    let v := constr:(wb (S k) x) in
    lazymatch type of u with @eq ?T ?start (?f ?y) =>
      lazymatch type of v with @eq ?R ?y' ?z =>
        constr_eq y y';
        let second := constr:(@f_equal R T f y' z v) in
        exact (@eq_trans T start (f y') (f z) u second)
      end
    end).

Local Ltac boundaryMapPath edge act :=
  let edgeType := type of edge in
  let actionType := type of act in
  lazymatch edgeType with
  | @eq ?M ?x ?y =>
    lazymatch actionType with
    | ?N -> ?V =>
      constr:(@f_equal M V ltac:(now exact_no_check act) x y edge)
    end
  end.

Local Ltac boundaryAppendPath first second :=
  let firstType := type of first in
  let secondType := type of second in
  lazymatch firstType with
  | @eq ?M ?x ?y =>
    lazymatch secondType with
    | @eq ?N ?y' ?z =>
      constr:(@eq_trans M x y ltac:(now exact_no_check z)
        first ltac:(now exact_no_check second))
    end
  end.

Local Definition leftRoute k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  ltac:(let first := constr:(wb k (D.(GFace) k q Hq a x)) in
    let cell := constr:(shiftCellFace p F k q Hq a x) in
    let action := constr:(matchingStepBoundary p F k) in
    let middle := boundaryMapPath cell action in
    let last := constr:(matchingStepBoundaryFace p F k q Hq a
      (shiftPrefixCell p (S k) F x)) in
    let tail := boundaryAppendPath middle last in
    let route := boundaryAppendPath first tail in
    exact route).

Local Definition squareType k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  leftRoute k q Hq a x = rightRoute k q Hq a x.

Local Transparent wb.

Local Definition wholeBoundaryProjection k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  ltac:(let goalType := eval unfold squareType in (squareType k q Hq a x) in
    lazymatch goalType with
    | @eq (@eq _ ?u ?v) ?l ?r =>
        exact (@matchingStepPathExt A p F k
          ltac:(now exact_no_check u) ltac:(now exact_no_check v)
          ltac:(now exact_no_check l) ltac:(now exact_no_check r))
    end).

Unset Keyed Unification.

Local Definition wholeBoundaryBaseType k q (Hq: q <= k) a (x: D.(G0) (S k)): Type :=
  ltac:(let projection := constr:(wholeBoundaryProjection k q Hq a x) in
    lazymatch type of projection with forall _ : ?T, _ => exact T end).

Local Definition baseFaceEdge k q (Hq: q <= k) a (m: P.(G0) (S k)) :=
  ltac:(let b := constr:(matchingPartialSplitFaceBase p F k q Hq a m) in
    let norm := constr:(splitBaseFaceFormula p F k q Hq a m) in
    lazymatch type of b with @eq ?T ?start ?mid =>
      lazymatch type of norm with @eq _ _ ?finish =>
        exact (@eq_trans T start mid ltac:(now exact_no_check finish) b ltac:(now exact_no_check norm))
      end
    end).
Local Definition normalizedBaseFace k q (Hq: q <= k) a
  (m: MatchingObject (shiftedPrefix (S p) (S k) F)) :=
  ltac:(let w := constr:(baseFaceEdge k q Hq a m) in
    let v := constr:(residualSplitFace k q Hq a m) in
    lazymatch type of w with @eq ?S (@f_equal ?T ?V ?read ?x ?y ?raw) ?finish =>
      let canon := constr:(@f_equal T V read x y ltac:(now exact_no_check v)) in
      let ty := constr:(@eq S canon ltac:(now exact_no_check finish)) in
      exact (ltac:(now exact_no_check w) : ty)
    end).
Local Transparent matchingPartialSplitEquiv matchingStepBridge.

Local Polymorphic Lemma read3Right {X Y: Type} (f: X -> Y)
  {a b c d: X} (u: a = b) (v: b = c) (w: c = d)
  (r: f a = f b) (s: f b = f c) (t: f c = f d)
  (hr: f_equal f u = r) (hs: f_equal f v = s) (ht: f_equal f w = t):
  f_equal f (u • (v • w)) = r • (s • t).
Proof. rewrite 2 eq_trans_map_distr. now rewrite hr, hs, ht. Defined.
Local Polymorphic Lemma read3Left {X Y: Type} (f: X -> Y)
  {a b c d: X} (u: a = b) (v: b = c) (w: c = d)
  (r: f a = f b) (s: f b = f c) (t: f c = f d)
  (hr: f_equal f u = r) (hs: f_equal f v = s) (ht: f_equal f w = t):
  f_equal f ((u • v) • w) = r • (s • t).
Proof. rewrite 2 eq_trans_map_distr. rewrite hr, hs, ht. now apply eqTransAssoc. Defined.

Local Ltac fromThreeReadouts lift h i j :=
  lazymatch type of h with @eq ?stack (@f_equal ?X ?Y ?rd ?a ?b ?u) ?r =>
    lazymatch type of i with @eq ?stack' (@f_equal ?X' ?Y' ?rd' ?b' ?c ?v) ?s =>
      lazymatch type of j with @eq ?stack'' (@f_equal ?X'' ?Y'' ?rd'' ?c' ?d ?w) ?t =>
        try constr_eq X X'; try constr_eq X X''; try constr_eq Y Y'; try constr_eq Y Y'';
        try constr_eq rd rd'; try constr_eq rd rd''; try constr_eq b b'; try constr_eq c c';
        let mk := constr:(@lift X Y rd a b ltac:(now exact_no_check c) ltac:(now exact_no_check d)
          u ltac:(now exact_no_check v) ltac:(now exact_no_check w)
          r ltac:(now exact_no_check s) ltac:(now exact_no_check t)) in
        let bind1 := constr:(mk h) in
        let bind2 := constr:(bind1 ltac:(now exact_no_check i)) in
        exact (bind2 ltac:(now exact_no_check j))
      end
    end
  end.

Section BasePoint.
Context (k q: nat) (Hq: q <= k) (a: A) (x: D.(G0) (S k)).

Let firstBaseRead := wholeBoundaryBase p k F (D.(GFace) k q Hq a x).
Let nextBaseRead := stepBoundaryBaseAp k (shiftCellFace p F k q Hq a x).
Let lastBaseRead := matchingStepBoundaryFaceBase p F k q Hq a (shiftPrefixCell p (S k) F x).
Let leftBaseRead := ltac:(fromThreeReadouts constr:(@read3Right) firstBaseRead nextBaseRead lastBaseRead).

Let firstBaseFace := matchingPartialSplitMapPathBase p F k
  (boundaryNaturality (S p) F (wgen k q a) x).
Let nextBaseFace := normalizedBaseFace k q Hq a (partialBoundary (S p) F (S k) x).
Let normFace := residualSplitFace k q Hq a (partialBoundary (S p) F (S k) x).
Let canonicalBaseMiddle := ltac:(
  lazymatch type of normFace with @eq ?S ?start ?finish =>
    let read := constr:(fun z: S => z.1) in
    let left := constr:(f_equal read normFace) in
    lazymatch type of nextBaseFace with @eq _ (@f_equal ?S' _ ?read' _ _ _) ?edge =>
      try constr_eq S S'; try constr_eq read read';
      let paths := type of left in
      let ty := constr:(@eq paths left ltac:(now exact_no_check edge)) in
      exact (ltac:(now exact_no_check nextBaseFace): ty)
    end
  end).
Let mappedBaseFace := stepFaceBaseAp k q Hq a (wb (S k) x).
Let highBaseRead := wholeBoundaryBase p (S k) F x.
Local Opaque wholeBoundary.
Let lastBaseLift := ltac:(lazymatch type of mappedBaseFace with
  @eq _ _ (@f_equal ?S ?T ?act ?b ?e ?path) =>
    exact (f_equal (@f_equal S T act b e) highBaseRead)
  end).
Let lastBaseFace := ltac:(
  lazymatch type of mappedBaseFace with @eq ?leftCarrier ?head ?middle =>
    lazymatch type of lastBaseLift with @eq ?rightCarrier ?otherMiddle ?tail =>
      let carrier := eval lazy beta iota zeta delta
        [MatchingStepPresentation GpdCone.conePresentation GpdCone.coneFace
         GFace projT1 projT2] in leftCarrier in
      let rightCarrier' := eval lazy beta iota zeta delta
        [MatchingStepPresentation GpdCone.conePresentation GpdCone.coneFace
         GFace projT1 projT2] in rightCarrier in
      try constr_eq carrier rightCarrier';
      let source := eval cbv beta zeta delta [wb] in middle in
      let target := eval cbv beta zeta delta [wb] in otherMiddle in
      constr_eq source target;
      exact (@eq_trans rightCarrier ltac:(now exact_no_check head)
        otherMiddle tail ltac:(now exact_no_check mappedBaseFace) lastBaseLift)
    end
  end).
Let rightBaseRead := ltac:(fromThreeReadouts constr:(@read3Left) firstBaseFace canonicalBaseMiddle lastBaseFace).

Local Definition projectedBase :=
  ltac:(let main := constr:(wholeBoundaryBaseModification k q Hq a x) in
    lazymatch type of leftBaseRead with @eq ?T ?start ?l =>
      lazymatch type of rightBaseRead with @eq _ ?finish ?r =>
        exact (@eq_trans T start l ltac:(now exact_no_check finish) leftBaseRead
          (@eq_trans T l ltac:(now exact_no_check r) ltac:(now exact_no_check finish)
            ltac:(now exact_no_check main) ltac:(now exact_no_check (eq_sym rightBaseRead))))
      end
    end).
End BasePoint.
Local Transparent wholeBoundary.
Section CellPoint.
Context (k q: nat) (Hq: q <= k) (a: A) (x: D.(G0) (S k)) (c: A).
Let firstCellRead := wholeBoundaryCell p k F (D.(GFace) k q Hq a x) c.
Let nextCellRead := stepBoundaryCellAp k (shiftCellFace p F k q Hq a x) c.
Let lastCellRead := matchingStepBoundaryFaceCell p F k q Hq a
  (shiftPrefixCell p (S k) F x) c.
Let leftCellRead := ltac:(fromThreeReadouts constr:(@read3Right) firstCellRead nextCellRead lastCellRead).
Let firstFaceRead := matchingPartialSplitMapPathCell p F k
  (boundaryNaturality (S p) F (wgen k q a) x) c.
Let nextFaceRead := matchingPartialSplitFaceCell p F k q Hq a
  (partialBoundary (S p) F (S k) x) c.
Let normFace := residualSplitFace k q Hq a (partialBoundary (S p) F (S k) x).
Let canonicalMiddle := ltac:(
  lazymatch type of normFace with @eq ?S ?start ?finish =>
    let read := constr:(fun z: S => (z.2 c).1) in
    let left := constr:(f_equal read normFace) in
    lazymatch type of nextFaceRead with @eq _ (@f_equal ?S' _ ?read' _ _ _) ?unit =>
      try constr_eq S S'; try constr_eq read read';
      let paths := type of left in
      let ty := constr:(@eq paths left ltac:(now exact_no_check unit)) in
      exact (ltac:(now exact_no_check nextFaceRead): ty)
    end
  end).
Let mappedFacePath := stepFaceCellAp k q Hq a (wb (S k) x) c.
Let topProjection := wholeBoundaryCell p (S k) F x c.
Local Opaque wholeBoundary.
Let lastFaceLift := ltac:(lazymatch type of mappedFacePath with @eq _ _ (@f_equal ?S ?T ?act ?b ?e ?path) => exact (f_equal (@f_equal S T act b e) topProjection) end).
Let lastFaceHeadCarrier := ltac:(lazymatch type of mappedFacePath with @eq ?T _ _ => let q := eval lazy beta iota zeta delta [MatchingStepPresentation GpdCone.conePresentation GpdCone.coneFace GFace projT1 projT2] in T in exact q end).
Let lastFaceRead := ltac:(
  lazymatch type of mappedFacePath with @eq _ ?head ?middle =>
    lazymatch type of lastFaceLift with @eq ?rightCarrier ?otherMiddle ?tail =>
      let carrier := eval lazy beta iota zeta delta
        [MatchingStepPresentation GpdCone.conePresentation GpdCone.coneFace
         GFace projT1 projT2 lastFaceHeadCarrier] in lastFaceHeadCarrier in
      let rightCarrier' := eval lazy beta iota zeta delta
        [MatchingStepPresentation GpdCone.conePresentation GpdCone.coneFace
         GFace projT1 projT2] in rightCarrier in
      constr_eq carrier rightCarrier';
      let source := eval cbv beta zeta delta [wb] in middle in
      let target := eval cbv beta zeta delta [wb] in otherMiddle in
      constr_eq source target;
      exact (@eq_trans rightCarrier ltac:(now exact_no_check head)
        otherMiddle tail ltac:(now exact_no_check mappedFacePath) lastFaceLift)
    end
  end).
Let rightCellRead := ltac:(fromThreeReadouts constr:(@read3Left) firstFaceRead canonicalMiddle lastFaceRead).
Let scalar := wholeBoundaryCellModification k q Hq a x c.
Local Definition cellReadout := ltac:(
  lazymatch type of leftCellRead with @eq ?T ?left ?l =>
    lazymatch type of rightCellRead with @eq _ ?right ?r =>
      lazymatch type of scalar with @eq _ _ (@eq_trans ?S ?aa ?bb ?dd ?i ?tail) =>
        let insertUnit := constr:(f_equal (@eq_trans S aa bb dd i) (eq_sym (eq_trans_refl_l tail))) in
        let inverse := constr:(eq_sym rightCellRead) in
        let cast := ltac:(fun path => lazymatch type of path with @eq _ ?z _ => z end) in
        let after := cast insertUnit in
        exact (@eq_trans T left l ltac:(now exact_no_check right) leftCellRead
          (@eq_trans T l ltac:(now exact_no_check after) ltac:(now exact_no_check right)
            ltac:(now exact_no_check scalar)
            (@eq_trans T ltac:(now exact_no_check after) ltac:(now exact_no_check r)
              ltac:(now exact_no_check right) ltac:(now exact_no_check insertUnit)
              ltac:(now exact_no_check inverse))))
      end
    end
  end).
End CellPoint.
Local Transparent wholeBoundary.

(** Fix the projection and its two readout types at the same universe instance. *)
Section BoundaryAssemblyPoint.
Context (k q: nat) (Hq: q <= k) (a: A) (x: D.(G0) (S k)).
Let projection := wholeBoundaryProjection k q Hq a x.
Let exactBaseType : Type :=
  ltac:(lazymatch type of projection with forall _ : ?T, _ => exact T end).
Let exactCellType : Type :=
  ltac:(lazymatch type of projection with forall _ : _, forall _ : ?T, _ => exact T end).

Local Lemma exactBaseProof: exactBaseType.
Proof.
  unfold exactBaseType.
  pose proof (projectedBase k q Hq a x) as witness.
  cbv beta zeta delta [leftRoute rightRoute firstTwo rightHead wb residualSplitFace] in witness |- *.
  lazy beta iota zeta delta [MatchingStep MatchingStepPresentation GpdCone.conePresentation G0]
    in witness |- *.
  try change (D.(GFace) k q Hq a x)
    with (FD.(phom) (residualWord (S p) (wgen k q a)) x).
  try change ((residualShiftPresentation C).(G0) k).(GDom)
    with (F.(pfObj) (p + S k)).(GDom) in witness.
  lazy beta iota zeta delta [GDom] in witness |- *.
  try change (D.(GFace) k q Hq a x)
    with (FD.(phom) (residualWord (S p) (wgen k q a)) x) in witness.
  lazymatch type of witness with
  | @eq ?T ?lhs ?rhs =>
    lazymatch goal with
    | |- @eq ?U ?left ?right =>
      constr_eq T U; constr_eq lhs left; constr_eq rhs right
    end
  end.
  now exact witness.
Defined.

Local Lemma exactCellProof: exactCellType.
Proof.
  intro c.
  pose proof (cellReadout k q Hq a x c) as witness.
  cbv beta zeta delta [leftRoute rightRoute firstTwo rightHead wb] in witness |- *.
  lazy beta iota zeta delta [MatchingStep MatchingStepPresentation GpdCone.conePresentation G0]
    in witness |- *.
  change (D.(GFace) k q Hq a x)
    with (FD.(phom) (residualWord (S p) (wgen k q a)) x).
  change ((residualShiftPresentation C).(G0) k).(GDom)
    with (F.(pfObj) (p + S k)).(GDom) in witness.
  lazy beta iota zeta delta [GDom] in witness |- *.
  change (D.(GFace) k q Hq a x)
    with (FD.(phom) (residualWord (S p) (wgen k q a)) x) in witness.
  lazymatch type of witness with
  | @eq ?T ?lhs ?rhs =>
    lazymatch goal with
    | |- @eq ?U ?left ?right =>
      constr_eq T U; constr_eq lhs left; constr_eq rhs right
    end
  end.
  now exact witness.
Defined.

Definition wholeBoundaryModification := projection exactBaseProof exactCellProof.
End BoundaryAssemblyPoint.

Local Polymorphic Lemma boundaryDoubleInverse {S T: Type}
  (f: S -> T) {s t: S} (cell: s = t) {a b: T}
  (prefix: a = f s) (suffix: f t = b) (right: a = b)
  (square: prefix • (f_equal f cell • suffix) = right):
  prefix • (f_equal f (eq_sym (eq_sym cell)) • suffix) = right.
Proof. now destruct cell. Defined.

Local Polymorphic Lemma boundaryReverseAssociation {T: Type}
  {a b c d: T} (head: a = b) (middle: b = c) (tail: c = d)
  (left: a = d) (square: left = (head • middle) • tail):
  head • (middle • tail) = left.
Proof.
  destruct tail, middle. now symmetry.
Defined.

Section OuterPoint.
Context (k q: nat) (Hq: q <= k) (a: A) (x: D.(G0) (S k)).
Let inner := wholeBoundaryModification k q Hq a x.
Definition wholeBoundaryActionModification :=
  ltac:(let square := constr:(inner) in
    let ty := type of square in
    let routes := eval cbv beta iota zeta delta [squareType leftRoute] in ty in
    lazymatch routes with
    | @eq _ (@eq_trans ?T ?u _ ?v ?prefix
        (@eq_trans _ _ _ _ (@f_equal ?S _ ?f ?s ?t ?cell) ?suffix)) ?right =>
      let build := constr:(@boundaryDoubleInverse S T f s t cell u v prefix suffix
        ltac:(now exact_no_check right)) in
      exact (build ltac:(now exact_no_check square))
    end).

Let actionSquare := wholeBoundaryActionModification.
Definition wholeBoundaryModelSquare :=
  ltac:(let square := constr:(actionSquare) in
    let ty := type of square in
    let routes := eval cbv beta iota zeta delta [rightRoute firstTwo] in ty in
    lazymatch routes with
    | @eq _ ?left (@eq_trans ?T ?u ?w ?v
        (@eq_trans _ _ ?m _ ?head ?middle) ?tail) =>
      let build := constr:(@boundaryReverseAssociation T u m w v head middle tail
        ltac:(now exact_no_check left)) in
      exact (build ltac:(now exact_no_check square))
    end).

End OuterPoint.

Local Transparent mapMatching pullbackMap.

End Modification.

(** The boundary and its face comparison in the argument order of the residual target. *)
Section Fields.
Context {A: HSet} (p: nat) (F: PathDiagramFamily (Op (νSemiShape A))).
Local Abbreviation D := (ofPsfTot A (wholeCellDiagram (S p) F)).

Definition matchingPartialSplitBoundary k (x: F.(pfObj) (S p + k)) :=
  wholeBoundary p k F x.

Definition matchingPartialSplitBoundaryFace k q (Hq: q <= k) a (x: D.(G0) (S k)) :=
  wholeBoundaryModelSquare p F k q Hq a x.

End Fields.
