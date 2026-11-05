(** Propositions and h-sets, with dependent sums and products. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics Funext SigT EqDec Equiv Univalence.
Import Logic.EqNotations.

Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.

(** Mere propositions and their dependent products. *)
Definition IsHProp@{u} (A: Type@{u}): Type@{u} := forall x y: A, x = y.

Lemma piHProp {A: Type} {P: A -> Type}
  (h: forall x, IsHProp (P x)): IsHProp (forall x, P x).
Proof.
  intros f g. apply functional_extensionality_dep; intro x. now apply h.
Qed.

Record HSet := {
  Dom:> Type;
  UIP {x y: Dom} {h g: x = y}: h = g;
}.

(** [unit] seen as an [HSet] *)

Lemma unit_UIP (x y: unit) (h g: x = y): h = g.
Proof.
  destruct g, x; now apply UIP_refl_unit.
Defined.

Lemma bool_UIP (x y: bool) (h g: x = y): h = g.
Proof.
  destruct g, x; now apply UIP_refl_bool.
Defined.

Definition hunit@{m}: HSet@{m} := {|
  Dom := unit;
  UIP := unit_UIP@{m};
|}.

Lemma hunit_ext (x y: hunit): x = y.
Proof.
  now destruct x, y.
Defined.

(** Every path in [unit] agrees with the canonical path [hunit_ext]. *)

Lemma hunit_ext_uniq {x y: unit} (p: x = y): p = hunit_ext x y.
Proof.
  now destruct p, x.
Defined.

Definition hbool@{m}: HSet@{m} := {|
  Dom := bool;
  UIP := bool_UIP@{m m m m};
|}.

(** [sigT] seen as a type constructor on [HSet] *)

Lemma sigT_eq {A: Type} {B} {x y: {a: A &T B a}}:
  (x.1; x.2) = (y.1; y.2) -> x = y.
Proof.
  now easy.
Defined.

Lemma sigT_decompose_eq {A: Type} {B} {x y: {a: A &T B a}} {p: x = y}:
  p = (= projT1_eq p; projT2_eq p).
Proof.
  now destruct p, x.
Defined.

Lemma sigT_decompose {A: Type} {B: A -> Type} {u v: {a: A &T B a}} {p q: u = v}
  {alpha: projT1_eq p = projT1_eq q}
  {beta: rew [fun r => rew [fun b: A => B b] r in u.2 = v.2] alpha in
   projT2_eq p = projT2_eq q}: p = q.
Proof.
  rewrite (sigT_decompose_eq (p := q)), (sigT_decompose_eq (p := p)).
  destruct u, v; simpl. now destruct beta, alpha.
Defined.

Lemma sigT_UIP {A: HSet} {B: A -> HSet} (x y: {a: A &T B a}) (p q: x = y):
  p = q.
Proof.
  unshelve eapply sigT_decompose. now apply A.(UIP). now apply (B y.1).(UIP).
Defined.

Definition hsigT {A: HSet} (B: A -> HSet): HSet := {|
  Dom := {a: A &T B a};
  UIP := sigT_UIP;
|}.

Set Warnings "-notation-overridden".

Notation "{ x & P }" := (hsigT (fun x => P%type)): type_scope.
Notation "{ x : A & P }" := (hsigT (A := A) (fun x => P%type)): type_scope.

(** [forall] defined over an [HSet] codomain *)

Lemma hpiT_decompose {A: Type} (B: A -> HSet)
  (f g: forall a: A, B a) (p: f = g):
  functional_extensionality_dep_good _ _
    (fun x => f_equal (fun H => H x) p) = p.
Proof.
  destruct p; now apply functional_extensionality_dep_good_refl.
Qed.

Definition hpiT_UIP {A: Type} (B: A -> HSet) (f g: forall a: A, B a)
  (p q: f = g): p = q.
Proof.
  rewrite <- hpiT_decompose with (p := p),
          <- hpiT_decompose with (p := q).
  f_equal.
  apply functional_extensionality_dep_good; intro a. now apply (B a).(UIP).
Qed.

Definition hpiT {A: Type} (B: A -> HSet): HSet.
Proof.
  exists (forall a: A, B a). now apply hpiT_UIP.
Defined.

Notation "'hforall' x .. y , P" :=
  (hpiT (fun x => .. (hpiT (fun y => P%type)) ..))
  (at level 10, x binder, y binder, P at level 200,
  format "'[  ' '[  ' 'hforall'  x  ..  y ']' ,  '/' P ']'"): type_scope.

(** [eq] over an [HSet], as an [HSet]  *)

Definition eq_hprop_UIP {A: Type} (h: forall x y: A, x = y) {x y: A}
  (p q: x = y): p = q :=
  eq_proofs_unicity_on (fun y => inl (h x y)) p q.

Definition hEq {A: HSet} (x y: A): HSet := {|
  Dom := x = y;
  UIP := fun p q α β => eq_hprop_UIP (fun p q => A.(UIP)) α β;
|}.

(** Retracts of h-sets. *)

Lemma retract_eq {A B: Type} (f: A -> B) (g: B -> A)
  (H: forall x, g (f x) = x) {x y: A} (p: x = y):
  p = eq_trans (eq_sym (H x)) (eq_trans (f_equal g (f_equal f p)) (H y)).
Proof.
  destruct p; simpl. destruct (H x). reflexivity.
Defined.

Lemma retract_UIP {A: Type} {B: HSet} (f: A -> B) (g: B -> A)
  (H: forall x, g (f x) = x) (x y: A) (p q: x = y): p = q.
Proof.
  rewrite (retract_eq f g H p).
  rewrite (retract_eq f g H q).
  now rewrite (@UIP B (f x) (f y) (f_equal f p) (f_equal f q)).
Defined.

(** The empty type, products and sums. *)

Unset Universe Minimization ToSet.

Definition hEmpty: HSet := {|
  Dom := Empty_set;
  UIP x y h g := match x with end;
|}.

Lemma prodUIP {X Y: HSet} (x y: X * Y) (h g: x = y): h = g.
Proof.
  unshelve eapply (retract_UIP (B := hsigT (A := X) (fun _ => Y))).
  - intro s. now exact (fst s; snd s).
  - intro s. now exact (s.1, s.2).
  - now intros [a b].
Defined.

Lemma sumUIP {X Y: HSet} (x y: X + Y) (h g: x = y): h = g.
Proof.
  unshelve eapply (retract_UIP
    (B := hsigT (A := hbool) (fun b: hbool => if b then X else Y))).
  - intros [a|b]. now exact (true; a). now exact (false; b).
  - intro s. now exact (match s.1 as b return (if b then X else Y) -> X + Y
                        with true => fun a => inl a | false => fun b => inr b
                        end s.2).
  - now intros [a|b].
Defined.

Definition prodSet (X Y: HSet): HSet :=
  {| Dom := X * Y; UIP := prodUIP |}.

(** Equal dependent pairs over the same h-set element have equal second components. *)
Lemma sigTSecond {A: HSet} {B: A -> Type} {x: A} {u v: B x}
  (e: (x; u) = (x; v)): u = v.
Proof.
  pose proof (projT2_eq e) as h.
  rewrite (@UIP A _ _ (projT1_eq e) eq_refl) in h. now exact h.
Defined.

(** Being an h-set is a property. *)
Lemma uipProp {A: Type}
  (p q: forall (x y: A) (u v: x = y), u = v): p = q.
Proof.
  repeat (apply functional_extensionality_dep; intro).
  now apply (eq_hprop_UIP (p _ _)).
Qed.

(** Paths in h-sets are propositions, so two maps between them induce
    an equivalence. *)
Definition pathEquiv {A: HSet} {x y x' y': A}
  (f: x = y -> x' = y') (g: x' = y' -> x = y):
  Equiv (x = y) (x' = y') :=
  qinvEquiv f g (fun p => A.(UIP)) (fun q => A.(UIP)).

Definition pathEquiv2 {A B: HSet} {x y: A} {x' y': B}
  (f: x = y -> x' = y') (g: x' = y' -> x = y):
  Equiv (x = y) (x' = y') :=
  qinvEquiv f g (fun p => A.(UIP)) (fun q => B.(UIP)).

(** The based-pair space over a fixed point of an HSet contracts onto the
    fibre *)

Definition baseContract {FrB: HSet} (E: FrB -> HSet) (D: FrB):
  Equiv {t: {D0: FrB &T E D0} &T D = t.1} (E D).
Proof.
  unshelve refine (qinvEquiv
    (fun x => rew [fun D0 => E D0] (eq_sym x.2) in x.1.2)
    (fun c => ((D; c); eq_refl)) _ _).
  - intros ((D0, c0), e). cbn in e. now destruct e.
  - intros c. now reflexivity.
Defined.

(** The contraction of a candidate total space: pairs of a point [D] of an
    HSet with a cell whose canonical image is identified with [D] project
    equivalently onto the cells (the fibres are singletons; [UIP] of the
    HSet collapses the identification component). *)

Lemma fillerContract {A B: HSet} (F: A -> B)
  (x: {D: B &T {d': A &T D = F d'}}):
  ((F x.2.1; (x.2.1; eq_refl)): {D: B &T {d': A &T D = F d'}}) = x.
Proof.
  destruct x as (D, (d', e)). cbn.
  refine (eq_existT_curried (eq_sym e) _).
  etransitivity.
  { now exact (rew_sigT_fst_const (eq_sym e) d' eq_refl). }
  now exact (f_equal (fun h => (d'; h)) (B.(UIP))).
Qed.

Definition fillerEquiv {A B: HSet} (F: A -> B):
  Equiv {D: B &T {d': A &T D = F d'}} A :=
  qinvEquiv (fun x => x.2.1) (fun a => (F a; (a; eq_refl)))
    (fillerContract F) (fun a => eq_refl).

(** Equality of HSets from equivalence of their carriers.

    From univalence, [hsetEq] turns an equivalence of the carriers of two HSets
    into an equality of the HSets: the [Dom] path comes from univalence, and the
    [UIP] field is proof-irrelevant ([eq_hprop_UIP]); functional
    extensionality proves equality of the transported fields. *)

Polymorphic Definition hsetEqIntro (h1 h2: HSet)
  (p: h1.(Dom) = h2.(Dom)): h1 = h2.
Proof.
  destruct h1 as [d1 u1], h2 as [d2 u2]; cbn in p; destruct p.
  apply (f_equal (fun u => {| Dom := d1; UIP := u |})).
  apply functional_extensionality_dep_good; intro x.
  apply functional_extensionality_dep_good; intro y.
  apply functional_extensionality_dep_good; intro a.
  apply functional_extensionality_dep_good; intro b.
  now apply (eq_hprop_UIP (u1 x y)).
Defined.

Polymorphic Lemma hsetEqIntroEta {A B: HSet} (p: A = B):
  hsetEqIntro A B (f_equal Dom p) = p.
Proof.
  destruct p. destruct A as [A h]. unfold hsetEqIntro; cbn.
  match goal with |- f_equal _ ?q = _ =>
    assert (E: q = eq_refl) by (now apply (eq_hprop_UIP (@uipProp A)));
    now rewrite E
  end.
Qed.

Polymorphic Definition hsetEq {h1 h2: HSet} (e: Equiv h1 h2): h1 = h2 :=
  hsetEqIntro h1 h2 (ua e).

Polymorphic Lemma hsetEqIntroRew (h1 h2: HSet) (p: h1.(Dom) = h2.(Dom)) (x: h1):
  rew [Dom] (hsetEqIntro h1 h2 p) in x = rew [fun T: Type => T] p in x.
Proof.
  destruct h1 as [d1 u1], h2 as [d2 u2]; cbn in p; destruct p; cbn.
  rewrite <- (rew_map Dom (fun u => {| Dom := d1; UIP := u |})).
  now apply rew_const.
Qed.

Polymorphic Lemma hsetEqRew {h1 h2: HSet} (e: Equiv h1 h2) (x: h1):
  rew [Dom] (hsetEq e) in x = e x.
Proof.
  unfold hsetEq. rewrite hsetEqIntroRew. now apply uaRew.
Qed.

Polymorphic Lemma hsetEqRewSym {h1 h2: HSet} (e: Equiv h1 h2) (x: h2):
  rew [Dom] (eq_sym (hsetEq e)) in x = invEq e x.
Proof.
  apply (eqvInj e).
  now exact (eq_sym (hsetEqRew e _)
    • (rew_sym_cancel_r (P := Dom) (hsetEq e) x • eq_sym (secEq e x))).
Qed.

Polymorphic Definition hsetEquivInd (A: HSet)
  (P: forall B: HSet, Equiv A B -> Type) (h: P A idEquiv)
  (B: HSet) (e: Equiv A B): P B e.
Proof.
  destruct A as [A u], B as [B v]. cbn in e.
  revert v.
  refine (equivInd (fun B e => forall v, P {| Dom := B; UIP := v |} e) _ e).
  intro v.
  assert (q: u = v).
  { repeat (apply functional_extensionality_dep; intro).
    now apply (eq_hprop_UIP (u _ _)). }
  destruct q. now exact h.
Defined.

Polymorphic Definition hsetEquivContr (A B: HSet) (e: Equiv A B):
  existT (fun C: HSet => Equiv A C) A idEquiv = (B; e) :=
  hsetEquivInd A (fun B e =>
    existT (fun C: HSet => Equiv A C) A idEquiv = (B; e)) eq_refl B e.

Polymorphic Definition hsetFamilyEquivInd {I: Type} (H: I -> HSet)
  (P: forall K: I -> HSet, (forall i, Equiv (H i) (K i)) -> Type)
  (h: P H (fun _ => idEquiv)) (K: I -> HSet)
  (e: forall i, Equiv (H i) (K i)): P K e.
Proof.
  assert (q: (fun i => existT (fun C: HSet => Equiv (H i) C) (H i) idEquiv)
    = (fun i => (K i; e i))).
  { apply functional_extensionality_dep. intro i. now apply hsetEquivContr. }
  pose (r := f_equal (fun z: forall i, {C: HSet &T Equiv (H i) C} =>
    existT (fun L: I -> HSet => forall i, Equiv (H i) (L i))
      (fun i => (z i).1) (fun i => (z i).2)) q).
  now exact (@eq_rect {L: I -> HSet &T forall i, Equiv (H i) (L i)}
    (H; fun _ => idEquiv) (fun z => P z.1 z.2) h (K; e) r).
Defined.

Polymorphic Definition hsetFamilyEquivInd2 {I: Type} {J: I -> Type}
  (H: forall i, J i -> HSet)
  (P: forall K: forall i, J i -> HSet,
    (forall i j, Equiv (H i j) (K i j)) -> Type)
  (h: P H (fun _ _ => idEquiv)) (K: forall i, J i -> HSet)
  (e: forall i j, Equiv (H i j) (K i j)): P K e :=
  hsetFamilyEquivInd (fun z: {i: I &T J i} => H z.1 z.2)
    (fun K e => P (fun i j => K (i; j)) (fun i j => e (i; j))) h
    (fun z => K z.1 z.2) (fun z => e z.1 z.2).

Polymorphic Definition hsetFamilyEquivInd4 {I: Type} {J: I -> Type}
  {K: forall i, J i -> Type} {L: forall i j, K i j -> Type}
  (H: forall i j k, L i j k -> HSet)
  (P: forall R: forall i j k, L i j k -> HSet,
    (forall i j k l, Equiv (H i j k l) (R i j k l)) -> Type)
  (h: P H (fun _ _ _ _ => idEquiv)) (R: forall i j k, L i j k -> HSet)
  (e: forall i j k l, Equiv (H i j k l) (R i j k l)): P R e :=
  hsetFamilyEquivInd (fun z: {i: I &T {j: J i &T {k: K i j &T L i j k}}} =>
      H z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun R e => P (fun i j k l => R (i; (j; (k; l))))
      (fun i j k l => e (i; (j; (k; l))))) h
    (fun z => R z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun z => e z.1 z.2.1 z.2.2.1 z.2.2.2).

(** H-set families correspond to maps of their total spaces. *)

Polymorphic Definition hsetTotalMap (B: HSet) (E: B -> HSet): {T: HSet &T T -> B} :=
  (hsigT E; fun x => x.1).

Polymorphic Definition hsetFiberFamily (B: HSet) (m: {T: HSet &T T -> B}): B -> HSet :=
  fun b => hsigT (A := m.1) (fun t => hEq b (m.2 t)).

(** An equivalence over the base identifies the corresponding maps. *)
Polymorphic Lemma hsetMapEq {B T U: HSet} (e: Equiv T U) (f: T -> B) (g: U -> B)
  (h: forall t, g (e t) = f t):
  ((T; f): {V: HSet &T V -> B}) = (U; g).
Proof.
  revert g h.
  refine (hsetEquivInd T
    (fun U e => forall g: U -> B, (forall t, g (e t) = f t) ->
      ((T; f): {V: HSet &T V -> B}) = (U; g)) _ U e).
  intros g h. apply f_equal.
  apply functional_extensionality. intro t. now symmetry; apply h.
Defined.

Polymorphic Lemma hsetFiberTotal (B: HSet) (E: B -> HSet):
  hsetFiberFamily B (hsetTotalMap B E) = E.
Proof.
  apply functional_extensionality. intro b.
  now exact (@hsetEq (hsetFiberFamily B (hsetTotalMap B E) b) (E b)
    (baseContract E b)).
Defined.

Polymorphic Lemma hsetTotalFiber (B: HSet) (m: {T: HSet &T T -> B}):
  hsetTotalMap B (hsetFiberFamily B m) = m.
Proof.
  destruct m as [T f].
  apply (@hsetMapEq B (hsigT (hsetFiberFamily B (T; f))) T (fillerEquiv f)).
  intros [b [t p]]. now symmetry; exact p.
Defined.

Polymorphic Definition hsetFamilyMapEquiv (B: HSet):
  Equiv (B -> HSet) {T: HSet &T T -> B} :=
  qinvEquiv (hsetTotalMap B) (hsetFiberFamily B) (hsetFiberTotal B) (hsetTotalFiber B).
