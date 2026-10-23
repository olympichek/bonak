(** Universe promotion of diagrams preserves carrier types and arrow maps.
    The lifted paths have the same endpoints and satisfy the diagram laws
    by preservation of path operations. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics.
From Bonak.Lib Require Import Logic Tactics Equiv HSet HGpd Funext.
From Bonak.Category Require Import Category.
From Bonak.Category.Bicategory Require Import HGpd2Cat PathDiagramLemmas
   LocallyDiscretePseudofunctor LocallyDiscrete Pseudofunctor Pseudonatural.

Set Universe Polymorphism.
Set Primitive Projections.
Set Printing Projections.

Local Definition narrowEq@{u v | u <= v} {A: Type@{u}} {x y: A}
  (p: @eq@{v} A x y): @eq@{u} A x y :=
  match p with eq_refl => eq_refl end.

Local Definition widenEq@{u v | u <= v} {A: Type@{u}} {x y: A}
  (p: @eq@{u} A x y): @eq@{v} A x y :=
  p.

Local Lemma widenNarrow@{u v | u <= v} {A: Type@{u}} {x y: A}
  (p: @eq@{v} A x y): widenEq (narrowEq p) = p.
Proof. now destruct p. Defined.

Local Definition pathUniverseEquiv@{u v | u <= v +} {A: Type@{u}} (x y: A):
  Equiv (@eq@{u} A x y) (@eq@{v} A x y).
Proof.
  refine (qinvEquiv widenEq narrowEq _ widenNarrow).
  intro p. now destruct p.
Defined.

Local Definition promoteHGpd@{u v + | u <= v +} (A: HGpd@{u}): HGpd@{v}.
Proof.
  refine {| GDom := A |}.
  intros x y p q h k.
  pose (e := pathUniverseEquiv@{u v} x y).
  apply (eqvInj (eqvInjEquiv (x := p) (y := q) e)).
  now apply (@GUIP A).
Defined.

Local Lemma widenSym@{u v a b | u <= v +} {A: Type@{u}} {x y: A} (p: @eq@{u} A x y):
  widenEq@{u v} (@eq_sym@{u a} A x y p) = @eq_sym@{v b} A x y (widenEq@{u v} p).
Proof. now destruct p. Defined.

Local Lemma widenTrans@{u v a b | u <= v +} {A: Type@{u}} {x y z: A}
  (p: @eq@{u} A x y) (q: @eq@{u} A y z):
  widenEq@{u v} (@eq_trans@{u a} A x y z p q) =
  @eq_trans@{v b} A x y z (widenEq@{u v} p) (widenEq@{u v} q).
Proof. now destruct p, q. Defined.

Local Lemma widenAp@{s u v | u <= v +} {A: Type@{s}} {B: Type@{u}}
  (f: A -> B) {x y: A} (p: @eq@{s} A x y):
  widenEq@{u v} (f_equal@{s u} f p) = f_equal@{s v} f p.
Proof. now destruct p. Defined.

Local Lemma widenApWiden@{u v | u <= v +} {A B: Type@{u}}
  (f: A -> B) {x y: A} (p: @eq@{u} A x y):
  widenEq@{u v} (f_equal@{u u} f p) = f_equal@{v v} f (widenEq@{u v} p).
Proof. now destruct p. Defined.

Local Definition promoteDiagramData@{c h u v + | u <= v +}
  {C: Category@{c h}} {ob: C.(CObj) -> HGpd@{u}} (F: PathDiagramData C ob):
  PathDiagramData C (fun a => (promoteHGpd (ob a) : HGpd@{v})).
Proof.
  refine (@Build_PathDiagramData C
    (fun a => (promoteHGpd (ob a) : HGpd@{v})) (fun a b f => F.(phom) f) _ _).
  - intro a. now exact (widenEq@{u v} (F.(pid) a)).
  - intros a b c f g x. now exact (widenEq@{u v} (F.(pcomp) f g x)).
Defined.

Local Definition promoteDiagram@{c h u v + | u <= v +}
  {C: Category@{c h}} {ob: C.(CObj) -> HGpd@{u}} (F: PathDiagram C ob):
  PathDiagram C (fun a => (promoteHGpd (ob a): HGpd@{v})).
Proof.
  pose (D := F.(pathData C ob)).
  pose (D' := (promoteDiagramData D:
    PathDiagramData C (fun a => (promoteHGpd (ob a): HGpd@{v})))).
  refine (@Build_PathDiagram C _ D' _ _ _).
  - apply pathDiagramUnitLOfPt. intros a b f x.
    unfold D', pidPt, phomEq. cbn [promoteDiagramData phom pcomp pid].
    cbn [promoteHGpd GDom] in x |- *.
    rewrite <- 2 widenApWiden@{u v}.
    rewrite <- (widenAp@{h u v} _ (C.(cidl) f)).
    rewrite <- widenSym@{u v _ _}, <- widenTrans@{u v _ _}.
    apply f_equal. now apply (pcompUnitLPt D (F.(pathUnitL C ob))).
  - apply pathDiagramUnitROfPt. intros a b f x.
    unfold D', pidPt, phomEq. cbn [promoteDiagramData phom pcomp pid].
    cbn [promoteHGpd GDom] in x |- *.
    rewrite <- widenApWiden@{u v}.
    rewrite <- (widenAp@{h u v} _ (C.(cidr) f)).
    rewrite <- widenSym@{u v _ _}, <- widenTrans@{u v _ _}.
    apply f_equal. now apply (pcompUnitRPt D (F.(pathUnitR C ob))).
  - apply pathDiagramAssocOfPt. intros a b c d f g h' x.
    unfold D', phomEq. cbn [promoteDiagramData phom pcomp].
    cbn [promoteHGpd GDom] in x |- *.
    rewrite <- widenApWiden@{u v}.
    rewrite <- (widenAp@{h u v} _ (C.(cassoc) f g h')).
    rewrite <- 3 widenTrans@{u v _ _}.
    apply f_equal. now apply (pcompAssocPt D (F.(pathAssoc C ob))).
Defined.

Local Definition promoteDiagramFamily@{c h u v + | u <= v +} {C: Category@{c h}}
  {ob: C.(CObj) -> HGpd@{u}} (F: PathDiagram C ob) :=
  @Build_PathDiagramFamily C (fun a => (promoteHGpd (ob a): HGpd@{v}))
    (@promoteDiagram C ob F).

(** Promote the target of a pseudofunctor on a locally discrete source. *)
Definition promotePseudofunctor@{c h u v + | u <= v +} {C: Category@{c h}}
  (F: Pseudofunctor (locallyDiscrete C) HGpd2Cat@{_ _ _ u _ _ _ _ _ _ _}):
  Pseudofunctor (locallyDiscrete C) HGpd2Cat@{_ _ _ v _ _ _ _ _ _ _} :=
  expandPseudofunctor (promoteDiagramFamily (contractPseudofunctor F).(pfStr)).

Section PromoteTransformation.
Universe c h u v.
Constraint u <= v.
Context {C: Category@{c h}} {obY: C.(CObj) -> HGpd@{v}}
  {obX: C.(CObj) -> HGpd@{u}} (Y: PathDiagram C obY) (X: PathDiagram C obX).

Local Abbreviation Yd := (pathData C obY Y).
Local Abbreviation Xd := (pathData C obX X).
Local Abbreviation YF := (@Build_PathDiagramFamily C obY Y).

Context (k: forall a, obY a -> obX a)
  (n: forall a b (f: C.(CHom) a b) x, k b (Yd.(phom) f x) = Xd.(phom) f (k a x))
  (nu: forall a x,
    f_equal (k a) (pidPt Yd a x) = n a a (C.(cid) a) x • pidPt Xd a (k a x))
  (np: forall a b c (f: C.(CHom) a b) (g: C.(CHom) b c) x,
    f_equal (k c) (Yd.(pcomp) f g x) • n a c (f ⨟ g) x =
    n b c g (Yd.(phom) f x) •
    (f_equal (Xd.(phom) g) (n a b f x) • Xd.(pcomp) f g (k a x))).

(** The heterogeneous comparison paths become a pseudonatural
    transformation in the source diagram's target universe. *)
Definition promoteTargetTransformation:
  Pseudonatural (expandPseudofunctor YF)
    (expandPseudofunctor (promoteDiagramFamily X)).
Proof.
  refine (pathDiagramTransformation YF (promoteDiagramFamily X) k
    (fun a b f x => widenEq@{u v} (n a b f x)) _ _).
  - intros a x. unfold happly.
    cbn [pfStr pfObj promoteDiagramFamily promoteDiagram pathData
      promoteDiagramData phom pcomp pid].
    cbn [promoteHGpd GDom] in x |- *.
    rewrite <- widenApWiden@{u v}.
    rewrite <- widenTrans@{u v _ _}.
    rewrite <- (widenAp@{v u v} _ (pidPt Yd a x)).
    now apply f_equal, nu.
  - intros a b c f g x.
    cbn [pfStr pfObj promoteDiagramFamily promoteDiagram pathData
      promoteDiagramData phom pcomp pid].
    cbn [promoteHGpd GDom] in x |- *.
    rewrite <- widenApWiden@{u v}.
    rewrite <- (widenAp@{v u v} _ (Yd.(pcomp) f g x)).
    rewrite <- 3 widenTrans@{u v _ _}.
    now apply f_equal, np.
Defined.
End PromoteTransformation.
