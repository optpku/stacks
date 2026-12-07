module

public import Mathlib.AlgebraicGeometry.Restrict

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

/-- A scheme germ consists of a scheme together with a distinguished point. -/
def Germ := Σ X : Scheme.{u}, X

namespace Germ

/-- The underlying scheme of a scheme germ. -/
def scheme (X : Germ) : Scheme.{u} :=
  X.1

/-- The distinguished point of a scheme germ. -/
def point (X : Germ) : X.scheme :=
  X.2

/-- Construct a germ from a scheme and one of its points. -/
def of (X : Scheme.{u}) (x : X) : Germ :=
  ⟨X, x⟩

/-- The underlying scheme of `of X x` is `X`. -/
theorem scheme_of (X : Scheme.{u}) (x : X) : (of X x).scheme = X := rfl

/-- The distinguished point of `of X x` is `x`. -/
theorem point_of (X : Scheme.{u}) (x : X) : (of X x).point = x := rfl

/-- The distinguished point, viewed as a point of an open neighborhood. -/
def pointIn (X : Germ) (U : X.scheme.Opens) (hx : X.point ∈ U) : U.toScheme :=
  ⟨X.point, hx⟩

/-- The canonical inclusion sends `X.pointIn U hx` to the distinguished point of `X`. -/
theorem pointIn_val (X : Germ) (U : X.scheme.Opens) (hx : X.point ∈ U) :
    U.ι (X.pointIn U hx) = X.point := rfl

namespace Hom

/-- A representative of a morphism of scheme germs, defined on an open neighborhood of the
source point and preserving the distinguished points. -/
structure Representative (X Y : Germ) where
  /-- The open neighborhood on which the representative is defined. -/
  neighborhood : X.scheme.Opens
  /-- The source point belongs to the representative's neighborhood. -/
  mem_neighborhood : X.point ∈ neighborhood
  /-- The scheme morphism defined on the neighborhood. -/
  hom : neighborhood.toScheme ⟶ Y.scheme
  /-- The representative sends the source point to the target point. -/
  map_point : hom (X.pointIn neighborhood mem_neighborhood) = Y.point

namespace Representative

/-- Construct a representative from a neighborhood, a scheme morphism on it, and the pointed
compatibility equation. -/
def of {X Y : Germ} (U : X.scheme.Opens) (hx : X.point ∈ U)
    (f : U.toScheme ⟶ Y.scheme) (hf : f (X.pointIn U hx) = Y.point) :
    Representative X Y :=
  ⟨U, hx, f, hf⟩

/-- The constructor `Representative.of` retains its neighborhood and morphism and preserves the
distinguished points. -/
theorem of_spec {X Y : Germ} (U : X.scheme.Opens) (hx : X.point ∈ U)
    (f : U.toScheme ⟶ Y.scheme) (hf : f (X.pointIn U hx) = Y.point) :
    (of U hx f hf).neighborhood = U ∧
      (of U hx f hf).hom = f ∧
      (of U hx f hf).hom
        (X.pointIn (of U hx f hf).neighborhood (of U hx f hf).mem_neighborhood) = Y.point := by
  exact ⟨rfl, rfl, hf⟩

/-- Two representatives are equivalent when their restrictions agree on a common smaller open
neighborhood of the source point. -/
def Equivalent {X Y : Germ} (f g : Representative X Y) : Prop :=
  ∃ (W : X.scheme.Opens) (_ : X.point ∈ W)
    (hWf : W ≤ f.neighborhood) (hWg : W ≤ g.neighborhood),
      X.scheme.homOfLE hWf ≫ f.hom = X.scheme.homOfLE hWg ≫ g.hom

/-- The common-neighborhood formulation of equivalence of representatives. -/
theorem equivalent_iff {X Y : Germ} (f g : Representative X Y) :
    Equivalent f g ↔
      ∃ (W : X.scheme.Opens) (_ : X.point ∈ W)
        (hWf : W ≤ f.neighborhood) (hWg : W ≤ g.neighborhood),
          X.scheme.homOfLE hWf ≫ f.hom = X.scheme.homOfLE hWg ≫ g.hom := Iff.rfl

/-- Agreement on a smaller neighborhood is an equivalence relation on representatives. -/
theorem equivalent_equivalence (X Y : Germ) :
    Equivalence (@Equivalent X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact ⟨f.neighborhood, f.mem_neighborhood, le_rfl, le_rfl, rfl⟩
  · rintro f g ⟨U, hx, hUf, hUg, h⟩
    exact ⟨U, hx, hUg, hUf, h.symm⟩
  · rintro f g h ⟨U, hxU, hUf, hUg, eU⟩ ⟨V, hxV, hVg, hVh, eV⟩
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, inf_le_left.trans hUf, inf_le_right.trans hVh, ?_⟩
    have eU' := congrArg (fun k ↦ X.scheme.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ k) eU
    have eV' := congrArg (fun k ↦ X.scheme.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ k) eV
    simp only [← Category.assoc, Scheme.homOfLE_homOfLE] at eU' eV'
    exact eU'.trans eV'

/-- The explicit setoid of neighborhood-defined representatives. -/
def setoid (X Y : Germ) : Setoid (Representative X Y) where
  r := Equivalent
  iseqv := equivalent_equivalence X Y

/-- The relation of `Representative.setoid` is agreement on a smaller neighborhood. -/
theorem setoid_iff {X Y : Germ} (f g : Representative X Y) :
    (setoid X Y).r f g ↔ Equivalent f g := Iff.rfl

end Representative
end Hom

/-- Morphisms of scheme germs are neighborhood-defined pointed morphisms modulo agreement on a
smaller neighborhood. -/
def Hom (X Y : Germ) := Quotient (Hom.Representative.setoid X Y)

namespace Hom

/-- Send a neighborhood representative to its germ morphism class. -/
def mk {X Y : Germ} (f : Representative X Y) : Hom X Y :=
  Quotient.mk (Representative.setoid X Y) f

/-- Two representatives determine the same germ morphism exactly when they agree on a common
smaller open neighborhood. -/
theorem mk_eq_mk_iff {X Y : Germ} (f g : Representative X Y) :
    mk f = mk g ↔ Representative.Equivalent f g := Quotient.eq

/-- Eliminate a germ morphism using a function on representatives that respects agreement on a
smaller neighborhood. -/
def lift {X Y : Germ} {α : Sort v} (F : Representative X Y → α)
    (hF : ∀ f g, Representative.Equivalent f g → F f = F g) : Hom X Y → α :=
  Quotient.lift F hF

/-- Evaluating `Hom.lift` on a represented germ morphism evaluates the representative function. -/
theorem lift_mk {X Y : Germ} {α : Sort v} (F : Representative X Y → α)
    (hF : ∀ f g, Representative.Equivalent f g → F f = F g)
    (f : Representative X Y) : lift F hF (mk f) = F f := rfl

/-- Every point belongs to the top open neighborhood of its scheme. -/
theorem mem_top (X : Germ) : X.point ∈ (⊤ : X.scheme.Opens) := trivial

/-- Restricting a global pointed morphism to the top open still preserves the distinguished
point. -/
theorem ofGlobal_mapPoint {X Y : Germ} (f : X.scheme ⟶ Y.scheme)
    (hf : f X.point = Y.point) :
    ((⊤ : X.scheme.Opens).ι ≫ f) (X.pointIn ⊤ (mem_top X)) = Y.point := by
  simpa only [Scheme.Hom.comp_apply, pointIn_val] using hf

/-- Regard a global pointed scheme morphism as a morphism of germs. -/
def ofGlobal {X Y : Germ} (f : X.scheme ⟶ Y.scheme) (hf : f X.point = Y.point) : Hom X Y :=
  mk (Representative.of ⊤ (mem_top X) ((⊤ : X.scheme.Opens).ι ≫ f)
    (ofGlobal_mapPoint f hf))

/-- A global pointed morphism is represented on the top open neighborhood. -/
theorem ofGlobal_mk {X Y : Germ} (f : X.scheme ⟶ Y.scheme) (hf : f X.point = Y.point) :
    ofGlobal f hf =
      mk (Representative.of ⊤ (mem_top X) ((⊤ : X.scheme.Opens).ι ≫ f)
        (ofGlobal_mapPoint f hf)) := rfl

namespace Representative

/-- The open neighborhood on which two representatives may be composed. -/
def compNeighborhood {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    X.scheme.Opens :=
  f.neighborhood.ι ''ᵁ (f.hom ⁻¹ᵁ g.neighborhood)

/-- The source point belongs to the neighborhood used for representative composition. -/
theorem mem_compNeighborhood {X Y Z : Germ} (f : Representative X Y)
    (g : Representative Y Z) : X.point ∈ compNeighborhood f g := by
  refine ⟨X.pointIn f.neighborhood f.mem_neighborhood, ?_, pointIn_val ..⟩
  change f.hom (X.pointIn f.neighborhood f.mem_neighborhood) ∈ g.neighborhood
  rw [f.map_point]
  exact g.mem_neighborhood

/-- The scheme morphism obtained by restricting the first representative to the preimage of the
second neighborhood and then composing with the second representative. -/
def compMap {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    (compNeighborhood f g).toScheme ⟶ Z.scheme :=
  (f.neighborhood.ι.isoImage (f.hom ⁻¹ᵁ g.neighborhood)).inv ≫
    (f.hom ∣_ g.neighborhood) ≫ g.hom

/-- The representative-level composite map preserves the distinguished points. -/
theorem compMap_point {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    compMap f g (X.pointIn (compNeighborhood f g) (mem_compNeighborhood f g)) = Z.point := by
  let p := X.pointIn (compNeighborhood f g) (mem_compNeighborhood f g)
  let q := (f.neighborhood.ι.isoImage (f.hom ⁻¹ᵁ g.neighborhood)).inv p
  have hq : (f.hom ⁻¹ᵁ g.neighborhood).ι q =
      X.pointIn f.neighborhood f.mem_neighborhood := by
    have e := congrArg (fun k ↦ k p)
      (Scheme.Opens.isoImage_ι_inv_ι f.neighborhood (f.hom ⁻¹ᵁ g.neighborhood))
    apply Subtype.ext
    simpa only [Scheme.Hom.comp_apply, Scheme.homOfLE_apply, q, p, pointIn,
      Scheme.Opens.ι_apply] using congrArg Subtype.val e
  have hr : (f.hom ∣_ g.neighborhood) q =
      Y.pointIn g.neighborhood g.mem_neighborhood := by
    apply g.neighborhood.ι.isOpenEmbedding.injective
    have e := congrArg (fun k ↦ k q) (morphismRestrict_ι f.hom g.neighborhood)
    simpa only [Scheme.Hom.comp_apply, hq, f.map_point, pointIn_val] using e
  change g.hom ((f.hom ∣_ g.neighborhood) q) = Z.point
  rw [hr]
  exact g.map_point

/-- Compose two neighborhood representatives on the canonical open neighborhood where their
scheme morphisms can be composed. -/
def comp {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    Representative X Z :=
  Representative.of (compNeighborhood f g) (mem_compNeighborhood f g)
    (compMap f g) (compMap_point f g)

/-- The neighborhood of a representative composite is the image of the relevant preimage open. -/
theorem comp_neighborhood {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    (comp f g).neighborhood = f.neighborhood.ι ''ᵁ (f.hom ⁻¹ᵁ g.neighborhood) := rfl

/-- The morphism of a representative composite is the composite of the canonical restriction
maps. -/
theorem comp_hom {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    (comp f g).hom =
      (f.neighborhood.ι.isoImage (f.hom ⁻¹ᵁ g.neighborhood)).inv ≫
        (f.hom ∣_ g.neighborhood) ≫ g.hom := rfl

/-- The domain of a composite representative is contained in the first domain. -/
theorem comp_neighborhood_le {X Y Z : Germ} (f : Representative X Y)
    (g : Representative Y Z) : (comp f g).neighborhood ≤ f.neighborhood :=
  f.neighborhood.ι_image_le _

/-- A composite representative factors through the domain of its second representative. -/
theorem comp_factors {X Y Z : Germ} (f : Representative X Y)
    (g : Representative Y Z) :
    ∃ k : (comp f g).neighborhood.toScheme ⟶ g.neighborhood.toScheme,
      k ≫ g.neighborhood.ι = X.scheme.homOfLE (comp_neighborhood_le f g) ≫ f.hom ∧
      (comp f g).hom = k ≫ g.hom := by
  dsimp only [comp, of, compNeighborhood, compMap]
  refine ⟨(f.neighborhood.ι.isoImage (f.hom ⁻¹ᵁ g.neighborhood)).inv ≫
    (f.hom ∣_ g.neighborhood), ?_, ?_⟩
  · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.Opens.isoImage_ι_inv_ι]
  · exact (Category.assoc _ _ _).symm

/-- Restricting a composite to any smaller domain with a compatible factorization computes
by composing that factorization with the second representative. -/
theorem comp_restrict {X Y Z : Germ} (f : Representative X Y)
    (g : Representative Y Z) {U : X.scheme.Opens} (hUf : U ≤ f.neighborhood)
    (k : U.toScheme ⟶ g.neighborhood.toScheme)
    (hk : k ≫ g.neighborhood.ι = X.scheme.homOfLE hUf ≫ f.hom) :
    ∃ hUc : U ≤ (comp f g).neighborhood,
      X.scheme.homOfLE hUc ≫ (comp f g).hom = k ≫ g.hom := by
  have hUc : U ≤ (comp f g).neighborhood := by
    intro x hx
    refine ⟨(⟨x, hUf hx⟩ : f.neighborhood.toScheme), ?_, rfl⟩
    change f.hom ((⟨x, hUf hx⟩ : f.neighborhood.toScheme)) ∈ g.neighborhood
    have e := congrArg (fun m ↦ m ⟨x, hx⟩) hk
    have e' : (k ⟨x, hx⟩).1 = f.hom ((⟨x, hUf hx⟩ : f.neighborhood.toScheme)) := by
      simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply,
        Scheme.homOfLE_apply', pointIn] using e
    exact e' ▸ (k ⟨x, hx⟩).2
  obtain ⟨l, hl, el⟩ := comp_factors f g
  refine ⟨hUc, ?_⟩
  have e : X.scheme.homOfLE hUc ≫ l = k := by
    apply (cancel_mono g.neighborhood.ι).mp
    rw [Category.assoc, hl, ← Category.assoc, Scheme.homOfLE_homOfLE]
    exact hk.symm
  rw [el, ← Category.assoc, e]

/-- Representative composition respects agreement on smaller neighborhoods in both variables. -/
theorem comp_respects {X Y Z : Germ} {f f' : Representative X Y}
    (hf : (setoid X Y).r f f') {g g' : Representative Y Z}
    (hg : (setoid Y Z).r g g') : (setoid X Z).r (comp f g) (comp f' g') := by
  obtain ⟨W, hxW, hWf, hWf', eW⟩ := hf
  obtain ⟨V, hyV, hVg, hVg', eV⟩ := hg
  let a := X.scheme.homOfLE hWf ≫ f.hom
  let T := W.ι ''ᵁ (a ⁻¹ᵁ V)
  let j : T.toScheme ⟶ V.toScheme :=
    (W.ι.isoImage (a ⁻¹ᵁ V)).inv ≫ (a ∣_ V)
  have hTW : T ≤ W := W.ι_image_le _
  have hxT : X.point ∈ T := by
    refine ⟨X.pointIn W hxW, ?_, rfl⟩
    change a (X.pointIn W hxW) ∈ V
    have ea : a (X.pointIn W hxW) = Y.point := by
      simpa only [a, Scheme.Hom.comp_apply, pointIn, Scheme.homOfLE_apply'] using
        f.map_point
    rw [ea]
    exact hyV
  have hj : j ≫ V.ι = X.scheme.homOfLE hTW ≫ a := by
    dsimp only [j]
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.Opens.isoImage_ι_inv_ι]
  have hjf : j ≫ V.ι = X.scheme.homOfLE (hTW.trans hWf) ≫ f.hom := by
    simpa only [a, ← Category.assoc, Scheme.homOfLE_homOfLE] using hj
  have hjf' : j ≫ V.ι = X.scheme.homOfLE (hTW.trans hWf') ≫ f'.hom := by
    have e := congrArg (fun m ↦ X.scheme.homOfLE hTW ≫ m) eW
    simp only [← Category.assoc, Scheme.homOfLE_homOfLE] at e
    exact hjf.trans e
  obtain ⟨hTc, ec⟩ := comp_restrict f g (hTW.trans hWf)
    (j ≫ Y.scheme.homOfLE hVg) (by simpa only [Category.assoc, Scheme.homOfLE_ι] using hjf)
  obtain ⟨hTc', ec'⟩ := comp_restrict f' g' (hTW.trans hWf')
    (j ≫ Y.scheme.homOfLE hVg') (by simpa only [Category.assoc, Scheme.homOfLE_ι] using hjf')
  refine ⟨T, hxT, hTc, hTc', ?_⟩
  rw [ec, ec']
  simpa only [Category.assoc] using congrArg (fun m ↦ j ≫ m) eV

end Representative

/-- Composition of germ morphisms, induced by composition of neighborhood representatives. -/
def comp {X Y Z : Germ} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.map₂ Representative.comp (@Representative.comp_respects X Y Z) f g

/-- Composition of represented germ morphisms is represented by the composite of their
representatives. -/
theorem comp_mk {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    comp (mk f) (mk g) = mk (Representative.comp f g) := rfl

/-- The identity morphism of a germ preserves its distinguished point. -/
theorem id_mapPoint (X : Germ) : (𝟙 X.scheme) X.point = X.point := rfl

/-- The identity morphism of a scheme germ. -/
def id (X : Germ) : Hom X X :=
  ofGlobal (𝟙 X.scheme) (id_mapPoint X)

/-- The identity germ morphism is represented by the canonical inclusion of the top open. -/
theorem id_mk (X : Germ) :
    id X = mk (Representative.of ⊤ (mem_top X)
      ((⊤ : X.scheme.Opens).ι ≫ 𝟙 X.scheme)
      (ofGlobal_mapPoint (𝟙 X.scheme) (id_mapPoint X))) := rfl

/-- Left identity law for composition of germ morphisms. -/
theorem id_comp {X Y : Germ} (f : Hom X Y) : comp (id X) f = f := by
  refine Quotient.inductionOn f ?_
  intro f
  let i := Representative.of ⊤ (mem_top X) ((⊤ : X.scheme.Opens).ι ≫ 𝟙 X.scheme)
    (ofGlobal_mapPoint (𝟙 X.scheme) (id_mapPoint X))
  change mk (Representative.comp i f) = mk f
  apply (mk_eq_mk_iff _ _).mpr
  obtain ⟨k, hk, ek⟩ := Representative.comp_factors i f
  let U := (Representative.comp i f).neighborhood ⊓ f.neighborhood
  refine ⟨U, ⟨(Representative.comp i f).mem_neighborhood, f.mem_neighborhood⟩,
    inf_le_left, inf_le_right, ?_⟩
  have e : X.scheme.homOfLE (inf_le_left : U ≤ (Representative.comp i f).neighborhood) ≫ k =
      X.scheme.homOfLE (inf_le_right : U ≤ f.neighborhood) := by
    apply (cancel_mono f.neighborhood.ι).mp
    rw [Category.assoc, hk]
    simp only [i, Representative.of, Category.comp_id, Scheme.homOfLE_ι]
  rw [ek, ← Category.assoc, e]

/-- Right identity law for composition of germ morphisms. -/
theorem comp_id {X Y : Germ} (f : Hom X Y) : comp f (id Y) = f := by
  refine Quotient.inductionOn f ?_
  intro f
  let i := Representative.of ⊤ (mem_top Y) ((⊤ : Y.scheme.Opens).ι ≫ 𝟙 Y.scheme)
    (ofGlobal_mapPoint (𝟙 Y.scheme) (id_mapPoint Y))
  change mk (Representative.comp f i) = mk f
  apply (mk_eq_mk_iff _ _).mpr
  obtain ⟨k, hk, ek⟩ := Representative.comp_factors f i
  refine ⟨(Representative.comp f i).neighborhood, (Representative.comp f i).mem_neighborhood,
    le_rfl, Representative.comp_neighborhood_le f i, ?_⟩
  simp only [Scheme.homOfLE_rfl, Category.id_comp]
  rw [ek]
  simpa only [i, Representative.of, Category.comp_id, Category.assoc] using hk

/-- Associativity of composition of germ morphisms. -/
theorem assoc {W X Y Z : Germ} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  refine Quotient.inductionOn₃ f g h ?_
  intro f g h
  change mk (Representative.comp (Representative.comp f g) h) =
    mk (Representative.comp f (Representative.comp g h))
  apply (mk_eq_mk_iff _ _).mpr
  let fg := Representative.comp f g
  let gh := Representative.comp g h
  let L := Representative.comp fg h
  let R := Representative.comp f gh
  obtain ⟨a, ha, ea⟩ := Representative.comp_factors f g
  obtain ⟨b, hb, eb⟩ := Representative.comp_factors g h
  obtain ⟨c, hc, ec⟩ := Representative.comp_factors fg h
  obtain ⟨d, hd, ed⟩ := Representative.comp_factors f gh
  let U := L.neighborhood ⊓ R.neighborhood
  have hUL : U ≤ L.neighborhood := inf_le_left
  have hUR : U ≤ R.neighborhood := inf_le_right
  have eab : W.scheme.homOfLE hUL ≫
        W.scheme.homOfLE (Representative.comp_neighborhood_le fg h) ≫ a =
      W.scheme.homOfLE hUR ≫ d ≫
        X.scheme.homOfLE (Representative.comp_neighborhood_le g h) := by
    apply (cancel_mono g.neighborhood.ι).mp
    simp only [Category.assoc, ha, Scheme.homOfLE_ι, hd]
    simp only [← Category.assoc, Scheme.homOfLE_homOfLE]
  have ecd : W.scheme.homOfLE hUL ≫ c = W.scheme.homOfLE hUR ≫ d ≫ b := by
    apply (cancel_mono h.neighborhood.ι).mp
    simp only [Category.assoc, hc, hb]
    rw [show fg.hom = a ≫ g.hom from ea]
    simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ g.hom) eab
  refine ⟨U, ⟨L.mem_neighborhood, R.mem_neighborhood⟩, hUL, hUR, ?_⟩
  change W.scheme.homOfLE hUL ≫ L.hom = W.scheme.homOfLE hUR ≫ R.hom
  rw [show L.hom = c ≫ h.hom from ec, show R.hom = d ≫ gh.hom from ed,
    show gh.hom = b ≫ h.hom from eb]
  simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ h.hom) ecd

end Hom
end Germ
end AlgebraicGeometry.Scheme
