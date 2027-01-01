module

public import SymPlGH.Even.Direct.EnclosedRoute
public import SymPlGH.Even.Direct.Route.RouteSeedFacts

/-!
# The enclosed strands of the seed

Lemma 14.20 (the owner of a completed coupon), Lemma 14.23
(Section 14) and Lemma 14.13 (the seed).

Renaming the word addresses of a recipe by a map injective on them that keeps their words keeps its number of enclosed
strands (`Expr.enclosedCount_renameWords`): the respelling of the renamed recipe is the respelling of the recipe
renamed (`Expr.respellFrom_renameWords`). Every owner of the owner seed reads, on its own block, the copies of the
words of a fixed recipe of the entrance (`word_shift_copyBase`), so it encloses as many strands as that fixed recipe
over the seed program. The fixed recipes are finitely many and do not depend on the input
(`EntranceCoupons.fixedRecipes`), so every owner of the seed encloses at most their total
(`EntranceCoupons.fixedEnclosed`) and the seed at most that many per node (`SeedPlan.ownerState_nodeEnclosedSum_le`).
At the route the nodes of the seed are at most its measure, which is polynomial in the size of the input, so the
enclosed strands of the seed are polynomially many (`routeSeedEnclosed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-- Rescaling a copied block index from `N` to `N'` keeps the renamed offset. -/
theorem rename_copy {N N' i a : ℕ} (g : ℕ → ℕ) (ha : a < N) :
    ((i + 1) * N + a) / N * N' + g (((i + 1) * N + a) % N) = (i + 1) * N' + g a := by
  have hN : 0 < N := by omega
  rw [show (i + 1) * N + a = N * (i + 1) + a by ring, Nat.mul_add_div hN, Nat.div_eq_of_lt ha, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

/-- **The respelling of a renamed recipe** is the respelling of the recipe with its copies renamed. -/
theorem respellFrom_renameWords {N N' : ℕ} (g : ℕ → ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (j : ℕ), r.Within N →
    (respellFrom N' j (r.renameWords g)).2 = (respellFrom N j r).2.renameWords fun b => b / N * N' + g (b % N)
  | .coupon l s t, j, h => by
      simp only [respellFrom, renameWords, coupon.injEq, true_and]
      exact ⟨(rename_copy g h.1).symm, by rw [show j + 2 = (j + 1) + 1 by omega, rename_copy g h.2]⟩
  | .identity w, j, h => by
      simp only [respellFrom, renameWords, identity.injEq]
      exact (rename_copy g h).symm
  | .cup w, j, h => by
      simp only [respellFrom, renameWords, cup.injEq]
      exact (rename_copy g h).symm
  | .cap w, j, h => by
      simp only [respellFrom, renameWords, cap.injEq]
      exact (rename_copy g h).symm
  | .comp f k, j, h => by
      simp only [respellFrom, renameWords]
      rw [respellFrom_fst, respellFrom_fst, addresses_renameWords, List.length_map, respellFrom_renameWords g f j h.1,
        respellFrom_renameWords g k _ h.2]
  | .tensor f k, j, h => by
      simp only [respellFrom, renameWords]
      rw [respellFrom_fst, respellFrom_fst, addresses_renameWords, List.length_map, respellFrom_renameWords g f j h.1,
        respellFrom_renameWords g k _ h.2]

/-- **Renaming the word addresses of a recipe by a map that keeps their words keeps its number of enclosed strands**
(Lemma 14.23: the strands read the words only through their letters). -/
theorem enclosedCount_renameWords {ws ws' : WordProgram} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    {g : ℕ → ℕ} {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length)
    (hg : ∀ a ∈ r.addresses, g a < ws'.length) (hword : ∀ a ∈ r.addresses, ws'.word (g a) = ws.word a) :
    enclosedCount ws' listOne tsrc (r.renameWords g) = enclosedCount ws listOne tsrc r := by
  unfold enclosedCount
  rw [addresses_renameWords, List.length_map, respellFrom_renameWords g r 0 hw]
  refine length_enclosedStarts_renameWords listOne tsrc (fun b hb => ?_) (fun b hb b' hb' e => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
    have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
    have hga : g r.addresses[i] < ws'.length := hg _ (List.getElem_mem hi)
    rw [show 0 + i + 1 = i + 1 by omega, rename_copy g ha,
      (copyRel_respellWords ws' r.addresses.length i hi (g r.addresses[i]) hga).word,
      hword _ (List.getElem_mem hi), (copyRel_respellWords ws r.addresses.length i hi r.addresses[i] ha).word]
  · obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
    obtain ⟨i', hi', rfl⟩ := mem_addresses_respellFrom hb'
    have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
    have ha' : r.addresses[i'] < ws.length := addresses_lt r hw _ (List.getElem_mem hi')
    have hga : g r.addresses[i] < ws'.length := hg _ (List.getElem_mem hi)
    have hga' : g r.addresses[i'] < ws'.length := hg _ (List.getElem_mem hi')
    rw [show 0 + i + 1 = i + 1 by omega, show 0 + i' + 1 = i' + 1 by omega, rename_copy g ha, rename_copy g ha'] at e
    have hpos : 0 < ws'.length := by omega
    have h₁ := congrArg (· / ws'.length) e
    rw [show (i + 1) * ws'.length + g r.addresses[i] = ws'.length * (i + 1) + g r.addresses[i] by ring,
      show (i' + 1) * ws'.length + g r.addresses[i'] = ws'.length * (i' + 1) + g r.addresses[i'] by ring,
      Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hga, Nat.div_eq_of_lt hga'] at h₁
    obtain rfl : i = i' := by omega
    rfl

/-- Shifting the words of a recipe is renaming them by the shift. -/
theorem shiftWords_eq_renameWords (o : ℕ) : ∀ r : SymPlGH.Record.Direct.Expr, r.shiftWords o = r.renameWords (· + o)
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f k => by simp only [shiftWords, renameWords, shiftWords_eq_renameWords o f, shiftWords_eq_renameWords o k]
  | .tensor f k => by
      simp only [shiftWords, renameWords, shiftWords_eq_renameWords o f, shiftWords_eq_renameWords o k]

end Expr

/-! ## The fixed recipes of the entrance and the seed -/

section Fixed

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'} {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The fixed recipes of the entrance**, listed: the vertex owners of both shores, the junctions of the grades `1`
to `N` of both shores, and the edge owner. -/
def EntranceCoupons.fixedRecipes : List SymPlGH.Record.Direct.Expr :=
  [false, true].flatMap (fun s => (List.range (E.fieldCount s)).map (E.vnode s) ++ (List.range' 1 E.N).map (E.jn s)) ++
    [E.edge]

/-- A fixed recipe of the entrance coupons is listed among them. -/
theorem EntranceCoupons.mem_fixedRecipes {r : SymPlGH.Record.Direct.Expr} (h : E.FixedRecipe r) :
    r ∈ E.fixedRecipes := by
  unfold EntranceCoupons.fixedRecipes
  rcases h with ⟨s, n, hn, rfl⟩ | ⟨s, j, hj₁, hj₂, rfl⟩ | rfl
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, by cases s <;> simp, ?_⟩)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, by cases s <;> simp, ?_⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨hj₁, by omega⟩, rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **The total of the enclosed strands of the fixed recipes** over a word program. -/
def EntranceCoupons.fixedEnclosed (ws : WordProgram) : ℕ :=
  (E.fixedRecipes.map (Expr.enclosedCount ws listOne tsrc)).sum

/-- The enclosed count of a fixed recipe is at most the fixed enclosed bound. -/
theorem EntranceCoupons.enclosedCount_le_fixedEnclosed (ws : WordProgram) {r : SymPlGH.Record.Direct.Expr}
    (h : E.FixedRecipe r) : Expr.enclosedCount ws listOne tsrc r ≤ E.fixedEnclosed listOne tsrc ws :=
  List.le_sum_of_mem (List.mem_map_of_mem (E.mem_fixedRecipes h))

/-- A fixed recipe lies within the fixed words. -/
theorem EntranceCoupons.fixedRecipe_within {r : SymPlGH.Record.Direct.Expr} (h : E.FixedRecipe r) :
    r.Within E.fixedWords.length := by
  rcases h with ⟨s, n, -, rfl⟩ | ⟨s, j, -, -, rfl⟩ | rfl
  · exact E.vnodeWithin s n
  · exact E.jnWithin s j
  · exact E.edgeWithin

/-- **Every owner of the owner seed encloses at most the total of the fixed recipes**
(Lemmas 14.20 and 14.23), so the seed
encloses at most that many strands per node. -/
theorem SeedPlan.ownerState_nodeEnclosedSum_le (S : SeedPlan) (nm : ℕ → ℕ → ℕ)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    nodeEnclosedSum listOne tsrc (S.ownerState T E nm).1.1 (S.ownerState T E nm).1.2.2 ≤
      (S.ownerState T E nm).1.2.2.length * E.fixedEnclosed listOne tsrc (seedProgram T E) := by
  have hZ : (S.state T E nm).1.1.length = (seedProgram T E).length := rfl
  have hF : E.fixedWords.length ≤ (seedProgram T E).length := by
    simp only [seedProgram, List.length_append]
    omega
  have hn : (S.state T E nm).1.2.2 = S.nodes T E nm := rfl
  unfold nodeEnclosedSum
  rw [← List.length_map (nodeEnclosedCount listOne tsrc (S.ownerState T E nm).1.1)]
  refine List.sum_le_length_nsmul _ _ fun n hn' => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn'
  rw [S.ownerState_nodes T E nm] at hv
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hv
  rcases hr : (S.nodes T E nm)[k].1 with l | r
  · simp [nodeEnclosedCount, ownerAt, hr]
  · have hfix := S.nodes_fixedRecipe states _ (List.getElem_mem hk) r hr
    have hwF := E.fixedRecipe_within hfix
    have hk' : k < (S.state T E nm).1.2.2.length := by rw [hn]; exact hk
    have hwords := word_shift_copyBase hZ hF hk' hwF
    have hwin := within_ownerProgram (F := E.fixedWords.length) hZ hk' hwF
    simp only [nodeEnclosedCount, ownerAt, hr, Sum.map_inr]
    show Expr.enclosedCount (ownerProgram (seedProgram T E).length E.fixedWords.length (S.state T E nm)) listOne tsrc
      (r.shiftWords (copyBase (seedProgram T E).length E.fixedWords.length k)) ≤ _
    rw [Expr.shiftWords_eq_renameWords]
    rw [Expr.shiftWords_eq_renameWords] at hwin
    rw [Expr.enclosedCount_renameWords listOne tsrc (Expr.Within.mono hF hwF)
      (fun a ha => addresses_lt _ _ hwin _ (by rw [Expr.addresses_renameWords]; exact List.mem_map_of_mem ha))
      hwords]
    exact E.enclosedCount_le_fixedEnclosed listOne tsrc _ hfix

end Fixed

/-! ## The seed at the route -/

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}
  {n : ℕ} (Cp : FramedCyclicPresentation D n)
  {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
  (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
    (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G kG)

include hseed in
/-- **The enclosed strands of the seed of the route are polynomially many**
(Lemmas 14.20, 14.23 and 14.13): every owner of the
seed encloses at most the total of the fixed recipes of the entrance, and the nodes of the seed are at most its
measure. -/
theorem routeSeedEnclosed (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    PolynomiallyBoundedBy (fun x => enclosedCountOf listOne tsrc (design.seed.run x)) (InputBits D).size := by
  refine ((PolynomiallyBoundedBy.const ((routeEnt X).fixedEnclosed listOne tsrc
    (seedProgram (routeTable X (routeTyping X)) (routeEnt X)))).mul
    (polynomiallyBounded_seed design.seed).1).mono_output fun x => ?_
  have hm := objectCount_le_measure (design.seed.run x)
  rw [routeSeed_run X Cp hseed x] at hm ⊢
  obtain ⟨states, grades⟩ := routeSeed_states X Cp x
  have statesV : ∀ v ∈ (seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).verts,
      v.state < (routeEnt X).fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x x.val.property.1.1 (routeSeedState X Cp x) hv
    exact states u
  rw [enclosedCountOf_eq _ _ (seed_owner_wellFormed (routeTable X (routeTyping X)) (routeEnt X) x
    x.val.property.1.1 (routeSeedState X Cp x) (routeTable X (routeTyping X)).q_nonzero states grades).recipes]
  have h := SeedPlan.ownerState_nodeEnclosedSum_le (routeEnt X) listOne tsrc
    (seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)) seedName statesV
  have hlen₀ : ((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
      (routeTable X (routeTyping X)) (routeEnt X) seedName).1.2.2.length ≤
      ((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
        (routeTable X (routeTyping X)) (routeEnt X) seedName).objectCount := by
    unfold MacroState.objectCount
    omega
  have hlen : ((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
      (routeTable X (routeTyping X)) (routeEnt X) seedName).1.2.2.length ≤
      stateMeasure (((seedPlanOf x x.val.property.1.1 seedName (routeSeedState X Cp x)).ownerState
        (routeTable X (routeTyping X)) (routeEnt X) seedName, 1) : DirectState MacroState G kG) :=
    le_trans hlen₀ hm
  calc _ ≤ _ := h
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hlen

end Route

end SymPlGH.Record.Direct
