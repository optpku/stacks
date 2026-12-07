# Reusable Ringed-Space Foundations

| Leaf | Owner | Downstream entry points |
| --- | --- | --- |
| `Definition` | Foundational structure-sheaf maps and pullback/composition comparisons. | `RingedSpace.Hom.commRingSheafPushforwardMap` and `Hom.StructureSheaf` APIs. |
| `Module/Definition` | Module categories, pullback, pushforward, and their adjunction. | `RingedSpace.Modules`, `Hom.pullback`, `Hom.pushforward`. |
| `IdealSubobject` | Minimal owner for ideals as subobjects of the structure module. | `IdealSubobject` and `IdealSubobject.toModule`. |
| `IdealSubobject/LocalGeneration` | Local generation as an independent property of an ideal. | `IdealSubobject.IsLocallyGeneratedBySections`. |
| `IdealSubobject/Kernel` | Kernel ideal of an arbitrary ringed-space morphism, without a closed-immersion hypothesis. | `Hom.{kernelIdealSubobject, kernelIdealSheaf, kernelIdealι, kernelIdealIso}`. |
| `IdealSubobject/Pullback` | Inverse-image ideal as the image of the pulled-back inclusion. | `I.pullbackMap f`, `I.pullback f`, `I.pullbackFactor f`, and universal/functorial laws in `IdealSubobject`. |
| `IdealSubobject/Pullback/LocalGeneration` | Preservation of local generation under inverse image. | The theorem and canonical instance `IdealSubobject.pullback_isLocallyGeneratedBySections`. |
| `IdealSubobject/Pullback/Kernel` | Interaction between inverse image and kernel ideals. | `IdealSubobject.pullback_eq_zero_iff_le_kernel` and `pullback_eq_bot_iff_le_kernel`. |
| `Module/ClosedImmersion` | Closed-immersion property and its categorical calculus, layered over the independent kernel owner. | `IsClosedImmersion.{of_isIso, comp, isMultiplicative, respectsIso}` and `Hom.{idealSheafSubobject, idealSheaf, idealSheafι}`. This is the unique owner of composition and isomorphism stability; the LRS layer inherits them by inverse image. |

The dependency direction is

```text
Module/Definition -> IdealSubobject
IdealSubobject -> IdealSubobject/{Kernel,Pullback,LocalGeneration}
IdealSubobject/Pullback + IdealSubobject/LocalGeneration
  -> IdealSubobject/Pullback/LocalGeneration
IdealSubobject/Kernel + IdealSubobject/Pullback
  -> IdealSubobject/Pullback/Kernel
IdealSubobject/Kernel -> Module/ClosedImmersion
```

The `RingedSpace.Modules` abbreviation reuses mathlib's canonical `SheafOfModules` Abelian
instance directly; this library deliberately does not register a second instance. In particular,
kernel ideals do not depend on closed immersions, and the pure pullback owner does not import the
kernel interaction leaf.
