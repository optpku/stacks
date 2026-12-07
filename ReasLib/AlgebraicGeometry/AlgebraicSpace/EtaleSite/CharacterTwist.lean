module

public import ReasLib.RepresentationTheory.IntegerCharacter
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TorsorProjection
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank

/-! # Character twists on the small étale site -/

@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory Opposite SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

/-- Slice sites of the small étale topology admit weak sheafification of abelian groups. -/
instance smallEtaleTopology_over_hasWeakSheafify_addCommGrpCat
    (X : AlgebraicSpace S) (V : smallEtaleSite X) :
    HasWeakSheafify ((smallEtaleTopology X).over V) AddCommGrpCat.{u + 1} := by
  infer_instance

/-- Slice sites of the small étale topology satisfy `WEqualsLocallyBijective` for abelian groups. -/
instance smallEtaleTopology_over_wEqualsLocallyBijective_addCommGrpCat
    (X : AlgebraicSpace S) (V : smallEtaleSite X) :
    ((smallEtaleTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by
  infer_instance


variable {W U : AlgebraicSpace S} {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- A subpresheaf cut out by character equations is a sheaf: those equations
can be checked on a covering sieve in the ambient sheaf. -/
theorem integerCharacterSubfunctor_isSheaf
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (hP : Presieve.IsSheaf J (P ⋙ forget AddCommGrpCat.{u + 1}))
    (σ : ∀ V, G →* Aut (P.obj V)) (χ : G →* ℤˣ)
    (hσ : ∀ {V V'} (f : V ⟶ V') (g : G),
      (σ V g).hom ≫ P.map f = P.map f ≫ (σ V' g).hom)
    (Q : Subfunctor (P ⋙ forget AddCommGrpCat.{u + 1}))
    (hQ : ∀ V a, a ∈ Q.obj V ↔ ∀ g : G, (σ V g).hom a = ((χ g : ℤˣ) : ℤ) • a) :
    Presieve.IsSheaf J Q.toFunctor := by
  apply (Q.isSheaf_iff hP).2
  intro V s hs
  apply (hQ V s).2
  intro g
  apply (hP _ hs).isSeparatedFor.ext
  intro T f hf
  have h := (hQ _ _).1 hf g
  change P.map f.op ((σ V g).hom s) = P.map f.op (((χ g : ℤˣ) : ℤ) • s)
  exact (CategoryTheory.congr_fun (hσ f.op g) s).trans
    (h.trans (map_zsmul (P.map f.op).hom _ _).symm)

/-- The abelian sheaf `ℤ̲(χ) = (q_* ℤ̲)^χ` on `U_étale`, as the objectwise
`χ`-equalizer of `q_* ℤ̲`. -/
noncomputable def integerCharacterAbelianSheaf
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ) :
    Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1} where
  obj :=
    { obj V := IntegerCharacter.invariants (pushforwardConstantIntegerAction ρ q (unop V)) χ
      map f :=
        IntegerCharacter.map χ ((pushforwardConstantInteger q).obj.map f)
          (fun g ↦ pushforwardConstantInteger_map_equivariant ρ q f g)
      map_id V := by
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        exact CategoryTheory.congr_fun ((pushforwardConstantInteger q).obj.map_id V) s.1
      map_comp f g := by
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        exact CategoryTheory.congr_fun ((pushforwardConstantInteger q).obj.map_comp f g) s.1 }
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u + 1})).2
    rw [isSheaf_iff_isSheaf_of_type]
    let Q : Subfunctor ((pushforwardConstantInteger q).obj ⋙ forget AddCommGrpCat.{u + 1}) :=
      { obj V := { a | ∀ g : G, ((pushforwardConstantIntegerAction ρ q V.unop) g).hom a = ((χ g : ℤˣ) : ℤ) • a }
        map := by
          intro V V' f a ha
          exact (IntegerCharacter.map χ ((pushforwardConstantInteger q).obj.map f)
            (fun g ↦ pushforwardConstantInteger_map_equivariant ρ q f g) ⟨a, ha⟩).2 }
    change Presieve.IsSheaf (smallEtaleTopology U) Q.toFunctor
    exact integerCharacterSubfunctor_isSheaf (pushforwardConstantInteger q).obj
      ((isSheaf_iff_isSheaf_of_type _ _).1
        ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u + 1})).1 (pushforwardConstantInteger q).property))
      (fun V ↦ pushforwardConstantIntegerAction ρ q V.unop) χ
      (fun f g ↦ pushforwardConstantInteger_map_equivariant ρ q f g) Q (fun _ _ ↦ Iff.rfl)

/-- The sheaf of `ℤ̲_U`-modules `ℤ̲(χ)` on `U_étale`. -/
noncomputable def integerCharacterSheaf
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ) :
    SheafOfModules.{u + 1} (CategoryTheory.Sheaf.ringSheafOfComm.{u + 1, u + 1, u} (constantIntegerRingSheaf U)) :=
  abelianSheaf_integerModules (integerCharacterAbelianSheaf ρ q χ)

/-- The underlying abelian sheaf of `integerCharacterSheaf` is `ℤ̲(χ)`. -/
noncomputable def integerCharacterSheaf_toSheaf
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ) :
    (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm.{u + 1, u + 1, u} (constantIntegerRingSheaf U))).obj (integerCharacterSheaf ρ q χ) ≅
      integerCharacterAbelianSheaf ρ q χ :=
  abelianSheaf_integerModules_toSheafIso (integerCharacterAbelianSheaf ρ q χ)

/-- The inclusion `ℤ̲(χ) ⟶ q_* ℤ̲` of abelian sheaves. -/
noncomputable def integerCharacterSheaf_ι
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ) :
    integerCharacterAbelianSheaf ρ q χ ⟶ pushforwardConstantInteger q where
  hom :=
    { app V := IntegerCharacter.inclusion (pushforwardConstantIntegerAction ρ q (unop V)) χ
      naturality := by
        intros
        apply AddCommGrpCat.ext
        intro s
        rfl }

/-- Sections of `ℤ̲(χ)` are the sections of `q_* ℤ̲` that transform according to `χ`. -/
theorem integerCharacterSheaf_spec
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ)
    (V : smallEtaleSite U) (a : (pushforwardConstantInteger q).obj.obj (op V)) :
    (∃ b, (integerCharacterSheaf_ι ρ q χ).hom.app (op V) b = a) ↔
      ∀ g : G,
        ((pushforwardConstantIntegerAction ρ q V) g).hom a =
          ((χ g : ℤˣ) : ℤ) • a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.2
  · intro ha
    exact ⟨⟨a, ha⟩, rfl⟩

/-- The abelian sheaf `F ⊗_ℤ ℤ̲(χ)` on `U_étale`. -/
noncomputable def tensorIntegerCharacter
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ)
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1} :=
  (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm.{u + 1, u + 1, u} (constantIntegerRingSheaf U))).obj
    (tensorObj (abelianSheaf_integerModules F) (integerCharacterSheaf ρ q χ))

/-- `tensorIntegerCharacter` is the underlying abelian sheaf of the tensor product of
`ℤ̲_U`-modules. -/
theorem tensorIntegerCharacter_def
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ)
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    tensorIntegerCharacter ρ q χ F =
      (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm.{u + 1, u + 1, u} (constantIntegerRingSheaf U))).obj
        (tensorObj (abelianSheaf_integerModules F)
          (integerCharacterSheaf ρ q χ)) := rfl

/-- The inclusion `F ⊗_ℤ ℤ̲(χ) ⟶ F ⊗_ℤ q_* ℤ̲` induced by `ℤ̲(χ) ⟶ q_* ℤ̲`. -/
noncomputable def tensorIntegerCharacter_incl
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ)
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    tensorIntegerCharacter ρ q χ F ⟶ tensorPushforwardConstantInteger q F :=
  (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm.{u + 1, u + 1, u} (constantIntegerRingSheaf U))).map
    (tensorHom (𝟙 (abelianSheaf_integerModules F))
      (abelianSheaf_integerModules_map (integerCharacterSheaf_ι ρ q χ)))

/-- Inclusion of `H^0(U, F ⊗ ℤ̲(χ))` into the `χ`-invariants of `H^0(U, F ⊗ q_* ℤ̲)`. -/
noncomputable def tensorIntegerCharacter_toInvariants
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ)
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    (globalSections U).obj (tensorIntegerCharacter ρ q χ F) ⟶
      IntegerCharacter.invariants (tensorPushforwardGlobalSectionsAction ρ q F) χ :=
  AddCommGrpCat.ofHom
    { toFun := fun s =>
        ⟨(globalSections U).map (tensorIntegerCharacter_incl ρ q χ F) s, sorry⟩
      map_zero' := by
        apply Subtype.ext
        exact map_zero _
      map_add' := by
        intro s t
        apply Subtype.ext
        exact map_add _ s t }

/-- The reverse comparison from character-twisted global sections to semi-invariant sections. -/
noncomputable def integerCharacterSheaf_globalSectionsInv
    (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q] (χ : G →* ℤˣ)
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    (globalSections U).obj (tensorIntegerCharacter ρ q χ F) ⟶
      IntegerCharacter.invariants (globalSectionsAction ρ q F) χ :=
  tensorIntegerCharacter_toInvariants ρ q χ F ≫
    IntegerCharacter.map χ (globalSectionsProjectionFormulaInv ρ q F)
      (fun g ↦ globalSectionsProjectionFormulaInv_equivariant ρ q F g)


variable (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] [IsFreeQuotient ρ q]
variable (χ : G →* ℤˣ) (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1})

set_option backward.isDefEq.respectTransparency false in
/-- The canonical integer-module construction preserves identity morphisms. -/
theorem integerCharacter_integerModules_map_id
    (H : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    abelianSheaf_integerModules_map (𝟙 H) = 𝟙 (abelianSheaf_integerModules H) := by
  change (PresheafOfModules.sheafification (constantIntegerRingPresheafToSheaf U)).map
    (𝟙 (abelianSheaf_constantIntegerPresheaf H)) = _
  exact (PresheafOfModules.sheafification (constantIntegerRingPresheafToSheaf U)).map_id _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical integer-module construction preserves composition. -/
theorem integerCharacter_integerModules_map_comp
    {H K L : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}}
    (f : H ⟶ K) (g : K ⟶ L) :
    abelianSheaf_integerModules_map (f ≫ g) =
      abelianSheaf_integerModules_map f ≫ abelianSheaf_integerModules_map g := by
  unfold abelianSheaf_integerModules_map
  rw [← Functor.map_comp]
  congr 1

omit [IsFree ρ] in
set_option backward.isDefEq.respectTransparency false in
/-- The identity acts trivially on the tensor pushforward sheaf. -/
theorem integerCharacter_tensorSmul_one :
    tensorPushforwardConstantIntegerSmul ρ q F (1 : G) = 𝟙 _ := by
  simp [tensorPushforwardConstantIntegerSmul, pushforwardConstantIntegerSmul_one,
    integerCharacter_integerModules_map_id, tensorPushforwardConstantInteger]

omit [IsFree ρ] in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring preserves the contravariant pullback composition law. -/
theorem integerCharacter_tensorSmul_mul (g h : G) :
    tensorPushforwardConstantIntegerSmul ρ q F (g * h) =
      tensorPushforwardConstantIntegerSmul ρ q F g ≫
        tensorPushforwardConstantIntegerSmul ρ q F h := by
  simp only [tensorPushforwardConstantIntegerSmul, pushforwardConstantIntegerSmul_mul,
    integerCharacter_integerModules_map_comp, ← Functor.map_comp,
    tensorHom_comp_tensorHom, Category.id_comp]

/-- The actual permutation action on sections of the tensor pushforward sheaf. -/
def tensorCharacterSectionAction (V : smallEtaleSite U) :
    G →* Aut ((tensorPushforwardConstantInteger q F).obj.obj (op V)) where
  toFun g :=
    { hom := (tensorPushforwardConstantIntegerSmul ρ q F g⁻¹).hom.app (op V)
      inv := (tensorPushforwardConstantIntegerSmul ρ q F g).hom.app (op V)
      hom_inv_id := by
        have h := integerCharacter_tensorSmul_mul ρ q F g⁻¹ g
        rw [inv_mul_cancel, integerCharacter_tensorSmul_one] at h
        exact (congrArg (fun f ↦ f.hom.app (op V)) h).symm
      inv_hom_id := by
        have h := integerCharacter_tensorSmul_mul ρ q F g g⁻¹
        rw [mul_inv_cancel, integerCharacter_tensorSmul_one] at h
        exact (congrArg (fun f ↦ f.hom.app (op V)) h).symm }
  map_one' := by
    apply Iso.ext
    change (tensorPushforwardConstantIntegerSmul ρ q F (1 : G)⁻¹).hom.app (op V) = 𝟙 _
    rw [inv_one, integerCharacter_tensorSmul_one]
    rfl
  map_mul' g h := by
    apply Iso.ext
    change (tensorPushforwardConstantIntegerSmul ρ q F (g * h)⁻¹).hom.app (op V) = _
    rw [mul_inv_rev, integerCharacter_tensorSmul_mul]
    rfl

/-- Restriction commutes with the tensor pushforward action. -/
theorem tensorCharacterSectionAction_natural
    {V V' : (smallEtaleSite U)ᵒᵖ} (f : V ⟶ V') (g : G) :
    (tensorCharacterSectionAction ρ q F V.unop g).hom ≫
        (tensorPushforwardConstantInteger q F).obj.map f =
      (tensorPushforwardConstantInteger q F).obj.map f ≫
        (tensorCharacterSectionAction ρ q F V'.unop g).hom :=
  ((tensorPushforwardConstantIntegerSmul ρ q F g⁻¹).hom.naturality f).symm

/-- The actual objectwise semi-invariant subsheaf of the tensor pushforward. -/
def tensorCharacterIsotypic : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1} where
  obj :=
    { obj V := IntegerCharacter.invariants (tensorCharacterSectionAction ρ q F V.unop) χ
      map f := IntegerCharacter.map χ ((tensorPushforwardConstantInteger q F).obj.map f)
        (fun g ↦ tensorCharacterSectionAction_natural ρ q F f g)
      map_id V := by
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        exact CategoryTheory.congr_fun ((tensorPushforwardConstantInteger q F).obj.map_id V) s.1
      map_comp f g := by
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        exact CategoryTheory.congr_fun ((tensorPushforwardConstantInteger q F).obj.map_comp f g) s.1 }
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u + 1})).2
    rw [isSheaf_iff_isSheaf_of_type]
    let Q : Subfunctor ((tensorPushforwardConstantInteger q F).obj ⋙ forget AddCommGrpCat.{u + 1}) :=
      { obj V := { a | ∀ g : G, ((tensorCharacterSectionAction ρ q F V.unop) g).hom a = ((χ g : ℤˣ) : ℤ) • a }
        map := by
          intro V V' f a ha
          exact (IntegerCharacter.map χ ((tensorPushforwardConstantInteger q F).obj.map f)
            (fun g ↦ tensorCharacterSectionAction_natural ρ q F f g) ⟨a, ha⟩).2 }
    change Presieve.IsSheaf (smallEtaleTopology U) Q.toFunctor
    exact integerCharacterSubfunctor_isSheaf (tensorPushforwardConstantInteger q F).obj
      ((isSheaf_iff_isSheaf_of_type _ _).1
        ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u + 1})).1 (tensorPushforwardConstantInteger q F).property))
      (fun V ↦ tensorCharacterSectionAction ρ q F V.unop) χ
      (fun f g ↦ tensorCharacterSectionAction_natural ρ q F f g) Q (fun _ _ ↦ Iff.rfl)

/-- Tensoring the character inclusion lands in the semi-invariant subsheaf. -/
def tensorCharacterDescentHom :
    tensorIntegerCharacter ρ q χ F ⟶ tensorCharacterIsotypic ρ q χ F where
  hom :=
    { app V := AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨(tensorIntegerCharacter_incl ρ q χ F).hom.app V s, sorry⟩
          map_zero' := by
            apply Subtype.ext
            exact map_zero _
          map_add' := by
            intro s t
            apply Subtype.ext
            exact map_add _ s t }
      naturality := by
        intro V V' f
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        exact CategoryTheory.congr_fun ((tensorIntegerCharacter_incl ρ q χ F).hom.naturality f) s }

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the tensor character inclusion, obtained by identity-coordinate
 evaluation on the torsor cover and gluing the resulting character tensors. -/
def tensorCharacterDescentInv :
    tensorCharacterIsotypic ρ q χ F ⟶ tensorIntegerCharacter ρ q χ F where
  hom :=
    { app := fun V ↦
        let localSection := fun (T : smallEtaleSite W)
            (s : (tensorCharacterIsotypic ρ q χ F).obj.obj
              (op ((etaleRestriction q).obj T))) ↦
          let V' := op ((etaleRestriction q).obj T)
          let vector : (integerCharacterAbelianSheaf ρ q χ).obj.obj V' :=
            ⟨(Finset.univ : Finset (Fin (Nat.card G))).sum (fun n ↦
              let g : G := (Finite.equivFin G).symm n
              ((χ g : ℤˣ) : ℤ) • characterBasis ρ q T g), by
                classical
                letI := Fintype.ofFinite G
                intro h
                have hact (g : G) :
                    ((pushforwardConstantIntegerAction ρ q ((etaleRestriction q).obj T) h).hom
                      (characterBasis ρ q T g)) = characterBasis ρ q T (g * h⁻¹) := by
                  have hm := pushforwardConstantIntegerSmul_mul ρ q g h⁻¹
                  have hm' := congrArg
                    (fun k ↦ k.hom.app (op ((etaleRestriction q).obj T))
                      (identityBasis ρ q T)) hm
                  simpa [characterBasis, pushforwardConstantIntegerAction] using hm'.symm
                have hact' (g : G) :
                    ((pushforwardConstantIntegerAction ρ q (unop V') h).hom
                      (characterBasis ρ q T g)) = characterBasis ρ q T (g * h⁻¹) := by
                  simpa [V'] using hact g
                rw [map_sum]
                simp only [map_zsmul]
                simp_rw [hact']
                let e : Fin (Nat.card G) ≃ G :=
                  (Finite.equivFin G).symm.trans (Equiv.mulRight h⁻¹)
                have hreindex :
                    (∑ n : Fin (Nat.card G),
                      ((χ ((Finite.equivFin G).symm n) : ℤˣ) : ℤ) •
                        characterBasis ρ q T ((Finite.equivFin G).symm n * h⁻¹)) =
                      ∑ g : G, ((χ (g * h) : ℤˣ) : ℤ) • characterBasis ρ q T g := by
                  refine Fintype.sum_equiv e _ _ ?_
                  intro n
                  simp [e, map_mul, mul_assoc]
                have hsum :
                    (∑ n : Fin (Nat.card G),
                      ((χ ((Finite.equivFin G).symm n) : ℤˣ) : ℤ) •
                        characterBasis ρ q T ((Finite.equivFin G).symm n)) =
                      ∑ g : G, ((χ g : ℤˣ) : ℤ) • characterBasis ρ q T g := by
                  refine Fintype.sum_equiv (Finite.equivFin G).symm _ _ (fun n ↦ rfl)
                rw [hreindex, hsum]
                simp_rw [map_mul]
                simp only [Finset.smul_sum]
                congr 1
                funext g
                simp [mul_comm, mul_left_comm, mul_assoc, smul_smul]⟩
          let coefficient := evalAtOne ρ q F T
            ((projectionFormulaIntegerInv q F).hom.app V' s.1)
          ((SheafOfModules.toSheafCompSheafToPresheafIso (CategoryTheory.Sheaf.ringSheafOfComm.{u + 1, u + 1, u} (constantIntegerRingSheaf U))).inv.app
            (tensorObj (abelianSheaf_integerModules F)
              (integerCharacterSheaf ρ q χ))).app V'
            (tensorSection (constantIntegerRingSheaf U) V'
              ((abelianSheaf_integerModules_toSheafIso F).inv.hom.app V' coefficient)
              ((abelianSheaf_integerModules_toSheafIso
                (integerCharacterAbelianSheaf ρ q χ)).inv.hom.app V' vector))
        (tensorIntegerCharacter ρ q χ F).property.amalgamateOfArrows
          (fun c : CharacterSections.Charts q V.unop ↦
            CharacterSections.chartToBase q V.unop c)
          (CharacterSections.charts_cover q V.unop)
          (fun c ↦ AddCommGrpCat.ofHom
            { toFun := fun s ↦ localSection c.right.unop
                ((tensorCharacterIsotypic ρ q χ F).obj.map
                  (CharacterSections.chartToBase q V.unop c).op s)
              map_zero' := by
                dsimp only [localSection]
                simp +instances only [evalAtOne, CharacterSections.pushforwardEvalIdentity,
                  CharacterSections.chartValue, map_zero, AddSubgroup.coe_zero,
                  tensorSection, TensorProduct.zero_tmul]
              map_add' := by
                intro s t
                have hval (x y : (tensorCharacterIsotypic ρ q χ F).obj.obj
                    (op ((etaleRestriction q).obj c.right.unop))) :
                    (x + y).1 = x.1 + y.1 := rfl
                dsimp only [localSection]
                simp +instances only [evalAtOne, CharacterSections.pushforwardEvalIdentity,
                  CharacterSections.chartValue, map_add, hval,
                  tensorSection, TensorProduct.add_tmul] })
          (by sorry)
      naturality := sorry }

/-- Tensoring with the character sheaf identifies the tensor product with its
character semi-invariant subsheaf. -/
def tensorCharacterDescentIso :
    tensorIntegerCharacter ρ q χ F ≅ tensorCharacterIsotypic ρ q χ F where
  hom := tensorCharacterDescentHom ρ q χ F
  inv := tensorCharacterDescentInv ρ q χ F
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The tensor character inclusion is invertible by the explicit descent map. -/
instance tensorCharacterDescentHom_isIso : IsIso (tensorCharacterDescentHom ρ q χ F) :=
  (tensorCharacterDescentIso ρ q χ F).isIso_hom


/-- Forgetting the subtype proof gives precisely the original tensor inclusion. -/
theorem tensorCharacterDescentHom_val (V : (smallEtaleSite U)ᵒᵖ)
    (s : (tensorIntegerCharacter ρ q χ F).obj.obj V) :
    ((tensorCharacterDescentHom ρ q χ F).hom.app V s).1 =
      (tensorIntegerCharacter_incl ρ q χ F).hom.app V s := rfl

/-- A semi-invariant global morphism factors sectionwise through the actual
semi-invariant subsheaf by attaching its transformation-law proof. -/
def globalCharacterSection
    (s : IntegerCharacter.invariants (tensorPushforwardGlobalSectionsAction ρ q F) χ) :
    (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology U)) ⟶ tensorCharacterIsotypic ρ q χ F where
  hom :=
    { app V := AddCommGrpCat.ofHom
        { toFun := fun n ↦ ⟨s.1.hom.app V n, by
            intro g
            have h := congrArg (fun t ↦ t.hom.app V n) (s.2 g)
            exact h⟩
          map_zero' := by
            apply Subtype.ext
            exact map_zero _
          map_add' := by
            intro m n
            apply Subtype.ext
            exact map_add _ m n }
      naturality := by
        intro V V' f
        apply AddCommGrpCat.ext
        intro n
        apply Subtype.ext
        exact CategoryTheory.congr_fun (s.1.hom.naturality f) n }

/-- Descend only semi-invariant global sections. This is not a retraction on
all sections of the regular representation, which would require averaging. -/
def tensorIntegerCharacter_fromInvariants :
    IntegerCharacter.invariants (tensorPushforwardGlobalSectionsAction ρ q F) χ ⟶
      (globalSections U).obj (tensorIntegerCharacter ρ q χ F) :=
  AddCommGrpCat.ofHom
    { toFun := fun s ↦ globalCharacterSection ρ q χ F s ≫
        (tensorCharacterDescentIso ρ q χ F).inv
      map_zero' := by
        change globalCharacterSection ρ q χ F 0 ≫ _ = 0
        have h : globalCharacterSection ρ q χ F 0 = 0 := by
          ext V n
          rfl
        rw [h, zero_comp]
      map_add' := by
        intro s t
        change globalCharacterSection ρ q χ F (s + t) ≫ _ = _
        have h : globalCharacterSection ρ q χ F (s + t) =
            globalCharacterSection ρ q χ F s + globalCharacterSection ρ q χ F t := by
          ext V n
          rfl
        rw [h, Preadditive.add_comp]
        rfl }

/-- Descent is inverse to the actual inclusion on semi-invariant sections. -/
theorem tensorIntegerCharacter_fromInvariants_toInvariants :
    tensorIntegerCharacter_fromInvariants ρ q χ F ≫
      tensorIntegerCharacter_toInvariants ρ q χ F = 𝟙 _ := by
  apply AddCommGrpCat.ext
  intro s
  apply Subtype.ext
  change (globalCharacterSection ρ q χ F s ≫ (tensorCharacterDescentIso ρ q χ F).inv) ≫
    tensorIntegerCharacter_incl ρ q χ F = s.1
  ext V n
  have h : globalCharacterSection ρ q χ F s ≫
      (tensorCharacterDescentIso ρ q χ F).inv ≫
        (tensorCharacterDescentIso ρ q χ F).hom = globalCharacterSection ρ q χ F s := by
    simp
  exact congrArg (fun f ↦ (f.hom.app V n).1) h

/-- The sectionwise inverse respects the specified character tensor sheaf. -/
theorem tensorIntegerCharacter_toInvariants_fromInvariants :
    tensorIntegerCharacter_toInvariants ρ q χ F ≫
      tensorIntegerCharacter_fromInvariants ρ q χ F = 𝟙 _ := by
  apply AddCommGrpCat.ext
  intro s
  have h : globalCharacterSection ρ q χ F (tensorIntegerCharacter_toInvariants ρ q χ F s) =
      s ≫ (tensorCharacterDescentIso ρ q χ F).hom := by
    ext V n
    rfl
  change globalCharacterSection ρ q χ F (tensorIntegerCharacter_toInvariants ρ q χ F s) ≫
    (tensorCharacterDescentIso ρ q χ F).inv = s
  rw [h]
  simp

/-- The canonical forward comparison: projection formula followed by actual
torsor character descent on the semi-invariant subsheaf. -/
def integerCharacterSheaf_globalSectionsHom :
    IntegerCharacter.invariants (globalSectionsAction ρ q F) χ ⟶
      (globalSections U).obj (tensorIntegerCharacter ρ q χ F) :=
  IntegerCharacter.map χ (globalSectionsProjectionFormulaHom ρ q F)
      (fun g ↦ globalSectionsProjectionFormulaHom_equivariant ρ q F g) ≫
    tensorIntegerCharacter_fromInvariants ρ q χ F


/-- The character subsheaf of a finite free-quotient torsor is locally free of rank one. -/
@[stacks 0727, instance]
instance integerCharacterSheaf_isFiniteLocallyFreeOfRankOne :
    SheafOfModules.IsFiniteLocallyFreeOfRank 1 (integerCharacterSheaf ρ q χ) :=
  sorry

/-- For every abelian coefficient sheaf, semi-invariant sections on the torsor
identify with global sections of its character twist. -/
@[stacks 0727]
noncomputable def integerCharacterSheaf_globalSections
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    IntegerCharacter.invariants (globalSectionsAction ρ q F) χ ≅
      (globalSections U).obj (tensorIntegerCharacter ρ q χ F) where
  hom := integerCharacterSheaf_globalSectionsHom ρ q χ F
  inv := integerCharacterSheaf_globalSectionsInv ρ q χ F
  hom_inv_id := by
    let e := globalSectionsPushforwardIso q ((etaleRestrictionSheaf q AddCommGrpCat.{u + 1}).obj F) ≪≫
      (globalSections U).mapIso (projectionFormulaInteger ρ q F)
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    let t := IntegerCharacter.map χ (globalSectionsProjectionFormulaHom ρ q F)
      (fun g ↦ globalSectionsProjectionFormulaHom_equivariant ρ q F g) s
    change globalSectionsProjectionFormulaInv ρ q F
      (tensorIntegerCharacter_toInvariants ρ q χ F
        (tensorIntegerCharacter_fromInvariants ρ q χ F t)).1 = s.1
    have h := CategoryTheory.congr_fun
      (tensorIntegerCharacter_fromInvariants_toInvariants ρ q χ F) t
    change tensorIntegerCharacter_toInvariants ρ q χ F
      (tensorIntegerCharacter_fromInvariants ρ q χ F t) = t at h
    rw [h]
    exact e.hom_inv_id_apply s.1
  inv_hom_id := by
    let e := globalSectionsPushforwardIso q ((etaleRestrictionSheaf q AddCommGrpCat.{u + 1}).obj F) ≪≫
      (globalSections U).mapIso (projectionFormulaInteger ρ q F)
    let a := IntegerCharacter.map χ (globalSectionsProjectionFormulaInv ρ q F)
      (fun g ↦ globalSectionsProjectionFormulaInv_equivariant ρ q F g)
    let b := IntegerCharacter.map χ (globalSectionsProjectionFormulaHom ρ q F)
      (fun g ↦ globalSectionsProjectionFormulaHom_equivariant ρ q F g)
    have h (t : IntegerCharacter.invariants (tensorPushforwardGlobalSectionsAction ρ q F) χ) :
        b (a t) = t := by
      apply Subtype.ext
      exact e.inv_hom_id_apply t.1
    apply AddCommGrpCat.ext
    intro s
    change tensorIntegerCharacter_fromInvariants ρ q χ F
      (b (a (tensorIntegerCharacter_toInvariants ρ q χ F s))) = s
    rw [h]
    exact CategoryTheory.congr_fun
      (tensorIntegerCharacter_toInvariants_fromInvariants ρ q χ F) s

/-- The forward global-sections comparison is the specified projection-and-descent map. -/
theorem integerCharacterSheaf_globalSections_hom
    (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1}) :
    (integerCharacterSheaf_globalSections ρ q χ F).hom =
      integerCharacterSheaf_globalSectionsHom ρ q χ F :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
