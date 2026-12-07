module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for relative cup products

This file records the compatibility between the relative cup product induced by an adjunction and
the right mate of a square of left adjoints.  The statement is categorical: derived categories and
geometric functors enter only through later specializations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX uX' uY uY' vX vX' vY vY'

namespace CategoryTheory

section

variable {DX : Type uX} {DX' : Type uX'} {DY : Type uY} {DY' : Type uY'}
variable [Category.{vX} DX] [Category.{vX'} DX']
variable [Category.{vY} DY] [Category.{vY'} DY']

/-- Lemma 21.33.5: the relative cup product is compatible with canonical derived base-change maps
when the square isomorphism is compatible with the four bifunctorial pullback-tensor
comparisons.  These are natural isomorphisms of curried bifunctors, as in
`Adjunction.TensorModel.comparisonNatIso`; no associators or unit constraints are needed.
For derived pullbacks these are the canonical bifunctorial isomorphisms of Stacks, Lemma 07A4.
Pointwise isomorphisms alone do not suffice. -/
@[stacks 0H9A]
theorem relativeDerivedCupProduct_baseChange_commSq
    {Lf : DY ⥤ DX} {Lf' : DY' ⥤ DX'} {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'}
    {Rf : DX ⥤ DY} {Rf' : DX' ⥤ DY'}
    (tensorX : DX ⥤ DX ⥤ DX) (tensorX' : DX' ⥤ DX' ⥤ DX')
    (tensorY : DY ⥤ DY ⥤ DY) (tensorY' : DY' ⥤ DY' ⥤ DY')
    (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
    (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg')
    (pullbackTensorIso_f :
      tensorY ⋙ (Functor.whiskeringRight DY DY DX).obj Lf ≅
        Lf ⋙ tensorX ⋙ (Functor.whiskeringLeft DY DX DX).obj Lf)
    (pullbackTensorIso_f' :
      tensorY' ⋙ (Functor.whiskeringRight DY' DY' DX').obj Lf' ≅
        Lf' ⋙ tensorX' ⋙ (Functor.whiskeringLeft DY' DX' DX').obj Lf')
    (pullbackTensorIso_g :
      tensorY ⋙ (Functor.whiskeringRight DY DY DY').obj Lg ≅
        Lg ⋙ tensorY' ⋙ (Functor.whiskeringLeft DY DY' DY').obj Lg)
    (pullbackTensorIso_g' :
      tensorX ⋙ (Functor.whiskeringRight DX DX DX').obj Lg' ≅
        Lg' ⋙ tensorX' ⋙ (Functor.whiskeringLeft DX DX' DX').obj Lg')
    (squareIsoTensorCommSq :
      ∀ A B : DY,
        CommSq
          (Lf'.map ((pullbackTensorIso_g.hom.app B).app A))
          (squareIso.hom.app ((tensorY.obj B).obj A))
          ((pullbackTensorIso_f'.hom.app (Lg.obj B)).app (Lg.obj A))
          (Lg'.map ((pullbackTensorIso_f.hom.app B).app A) ≫
            ((pullbackTensorIso_g'.hom.app (Lf.obj B)).app (Lf.obj A)) ≫
            (tensorX'.map (squareIso.inv.app B)).app (Lg'.obj (Lf.obj A)) ≫
            (tensorX'.obj (Lf'.obj (Lg.obj B))).map (squareIso.inv.app A)))
    (K L : DX) :
    let ηK := DerivedBaseChange.app adj_f adj_f' squareIso K
    let ηL := DerivedBaseChange.app adj_f adj_f' squareIso L
    let ηKL := DerivedBaseChange.app adj_f adj_f' squareIso ((tensorX.obj L).obj K)
    CommSq
      (Lg.map
        (adj_f.relativeDerivedCupProduct tensorY tensorX
          (fun A B ↦ (pullbackTensorIso_f.hom.app A).app B) L K))
      ((pullbackTensorIso_g.hom.app (Rf.obj L)).app (Rf.obj K) ≫
        (tensorY'.map ηL).app (Lg.obj (Rf.obj K)) ≫
        (tensorY'.obj (Rf'.obj (Lg'.obj L))).map ηK)
      (ηKL ≫ Rf'.map ((pullbackTensorIso_g'.hom.app L).app K))
      (adj_f'.relativeDerivedCupProduct tensorY' tensorX'
        (fun A B ↦ (pullbackTensorIso_f'.hom.app A).app B) (Lg'.obj L) (Lg'.obj K)) := sorry

end

end CategoryTheory
