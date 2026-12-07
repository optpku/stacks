# Essentially Constant Diagram Proof Debt

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `EssentiallyConstant/Diagram` | `IsFiltered.IsEssentiallyConstant.of_isTerminal`, `IsCofiltered.IsEssentiallyConstant.of_isInitial` | Use the canonical cocone at a terminal index, or cone at an initial index, with the identity distinguished leg and the universal comparison morphisms as the eventual-factorization data. |
| `EssentiallyConstant/Transport` | `whiskerFinal`, `of_whiskerFinal`, `whiskerFinal_iff` and their initial/cofiltered duals | Transport essentially constant presentations in both directions along final or initial reindexing functors, using the canonical comparison between the two (co)limit presentations. |
| `EssentiallyConstant/FullSubcategory` | filtered/cofiltered `of_comp_ι` and `comp_ι_iff` | Lift the ambient presentation vertex through a retract-closed full subcategory: its split distinguished leg exhibits it as a retract of a diagram object, after which fullness lifts all presentation maps. |
| `EssentiallyConstant/FullSubcategory/Comparison` | `colimitIsoOfFinal_hom_ι`, `colimitIsoOfFinal_ι_inv` and their limit duals | Normalize the explicitly composed comparison isomorphisms using the selected essentially constant presentation, transport across the diagram isomorphism, and the standard final/initial comparison formulas. |
| `EssentiallyConstant/Retract` | `IsFiltered.IsEssentiallyConstant.isStableUnderRetracts` | Transport an essentially constant colimit presentation across a diagram retract, splitting the induced idempotent on its vertex in the idempotent-complete target. |
| `EssentiallyConstant/Retract` | `IsCofiltered.IsEssentiallyConstant.isStableUnderRetracts` | Dualize the filtered retract argument for essentially constant limit presentations. |
| `EssentiallyConstant/Biproduct` | `IsFiltered.IsEssentiallyConstant.biprod` | Combine the two presentation cocones and synchronize their distinguished stages and eventual factorizations using filteredness. |
| `EssentiallyConstant/Biproduct` | `IsFiltered.IsEssentiallyConstant.biprod_iff` | Combine binary-biproduct closure with retract stability for the two summands. |
| `EssentiallyConstant/Biproduct` | `IsCofiltered.IsEssentiallyConstant.biprod` | Construct the dual binary-biproduct presentation and synchronize predecessor stages using cofilteredness. |
| `EssentiallyConstant/Biproduct` | `IsCofiltered.IsEssentiallyConstant.biprod_iff` | Combine the cofiltered closure theorem with retract stability for the two summands. |
