module

public import SymPlGH.Problem.TypedPendantCode

/-!
# Exact value of a typed pendant substitution

The table at the root sums the selected binary interaction over the
prescribed leaf domain. Each consumed occurrence contributes one such
factor. The companion and domain factors on old vertices remain in
the assignment sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.FixedGadgetNetwork

variable {C R : Type} [Fintype C] [CommSemiring R]
variable {b u dt : ℕ}

/-- The row-sum unary produced by a leaf at the specified domain. -/
def unaryTable
    (M : Fin b → Matrix C C R) (D : Fin dt → Set C)
    (selected : Fin b) (leafTag : Fin dt) (colour : C) : R :=
  ∑ y : C, M selected colour y * indicator (D leafTag) y

private theorem template_signature
    (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (selected : Fin b) (leafTag : Fin dt)
    (τ : Fin 1 → C) :
    templateSignature (template u selected leafTag) M (extendedUnaries U D) τ =
      unaryTable M D selected leafTag (τ 0) := by
  unfold templateSignature unaryTable
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) =
      Sum.inl (0 : Fin 1) := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) =
      Sum.inr (0 : Fin 1) := by decide
  simp [factor, template, selectedPendantTemplate, Template.code,
    MixedCode.binaryValue, MixedCode.unaryValue, mergeColor,
    Equiv.funUnique, Equiv.piUnique, h0, h1, extendedUnaries,
    ← Fin.val_natAdd]

private def rootedWeight (g : MixedCode) (σ : Fin g.vertices → C)
    (table : C → R) (root : ℕ) : R :=
  if hv : root < g.vertices then table (σ ⟨root, hv⟩) else 1

private theorem gate_factor
    (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (selected : Fin b) (leafTag : Fin dt)
    (g : MixedCode) (σ : Fin g.vertices → C) (root : ℕ) (hv : root < g.vertices) :
    gateFactor [template u selected leafTag] M (extendedUnaries U D) g.vertices σ
      (0, [root]) = rootedWeight g σ (unaryTable M D selected leafTag) root := by
  have hgate : Gate.Valid [template u selected leafTag] g.vertices (0, [root]) := by
    simp [Gate.Valid, gateTemplate, template, selectedPendantTemplate, hv]
  rw [gateFactor, dite_eq_left hgate]
  have hp : [root].length = (template u selected leafTag).boundary := rfl
  have hr : ∀ v ∈ [root], v < g.vertices := by simpa using hv
  change templateSignature (template u selected leafTag) M (extendedUnaries U D)
    (portsColor (template u selected leafTag) [root] hp hr σ) = _
  refine (template_signature M U D selected leafTag
    (portsColor (template u selected leafTag) [root] hp hr σ)).trans ?_
  simp [portsColor, rootedWeight, template, selectedPendantTemplate, hv]

private theorem compile_sum
    (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (selected : Fin b) (leafTag : Fin dt)
    (g : MixedCode) (hgood : g.Valid b (u + dt)) (vs : List ℕ)
    (hvs : ∀ v ∈ vs, v < g.vertices) :
    let out := compile [template u selected leafTag] (pendantNetwork g vs)
    (∑ σ : Fin out.vertices → C, factor out M (extendedUnaries U D) σ) =
      ∑ σ : Fin g.vertices → C, factor g M (extendedUnaries U D) σ *
        (vs.map (rootedWeight g σ (unaryTable M D selected leafTag))).prod := by
  let t := template u selected leafTag
  have ht : ∀ s ∈ [t], s.code.Valid b (u + dt) := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact template_valid selected leafTag
  have hgate : ∀ (a : Gate), a ∈ vs.map (fun v => (0, [v])) →
      a.Valid [t] g.vertices := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    simp [Gate.Valid, gateTemplate, t, template, selectedPendantTemplate, hvs v hv]
  dsimp only [pendantNetwork]
  rw [sum_factor_compile [t] ht M (extendedUnaries U D) g.vertices g
    (vs.map (fun v => (0, [v]))) hgood le_rfl hgate]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  exact gate_factor M U D selected leafTag g σ v (hvs v hv)

omit [Fintype C] in
private theorem ordinaryUnary_product
    (g : MixedCode) (hg : g.Valid b (u + 1))
    (U : Fin u → C → R) (N : C → R) (σ : Fin g.vertices → C) :
    (g.unaries.map (unaryValue g.vertices (u + 1) (appendOne U N) σ)).prod =
      ((companionCode u g).unaries.map (unaryValue g.vertices u U σ)).prod *
        ((roots u g).map (rootedWeight g σ N)).prod := by
  let f := unaryValue g.vertices (u + 1) (appendOne U N) σ
  have hsplit := (List.prod_map_filter_mul_prod_map_filter_not
    (fun mark : ℕ × ℕ => mark.2 < u) f g.unaries).symm
  have hmarkers : (g.unaries.filter (fun mark => decide (¬mark.2 < u))) =
      g.unaries.filter (fun mark => decide (mark.2 = u)) := by
    apply List.filter_congr
    intro mark hm
    have hv := (hg.2 mark hm).2
    simp [show (¬mark.2 < u) ↔ mark.2 = u by omega]
  rw [hmarkers] at hsplit
  unfold roots
  rw [hsplit, List.map_map]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro mark hm
    obtain ⟨hm, hlt⟩ := List.mem_filter.mp hm
    have hv := (hg.2 mark hm).1
    have hlabel := (hg.2 mark hm).2
    have hsmall := of_decide_eq_true hlt
    simp only [f, unaryValue, hv, hlabel, hsmall, and_self, dite_eq_left]
    change appendOne U N (Fin.castAdd 1 ⟨mark.2, hsmall⟩) (σ ⟨mark.1, hv⟩) =
      U ⟨mark.2, hsmall⟩ (σ ⟨mark.1, hv⟩)
    rw [appendOne_old]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro mark hm
    obtain ⟨hm, hlabel⟩ := List.mem_filter.mp hm
    have hv := (hg.2 mark hm).1
    have hlt := (hg.2 mark hm).2
    have hid : (⟨mark.2, hlt⟩ : Fin (u + 1)) = Fin.last u :=
      Fin.ext (of_decide_eq_true hlabel)
    simp only [Function.comp_apply, rootedWeight, f, unaryValue, hv, hlt, and_self,
      dite_eq_left, hid, appendOne_aux]

private theorem factor_source
    (g : MixedCode) (hg : g.Valid b (u + 1)) (δ : Fin g.vertices → Fin dt)
    (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (N : C → R) (σ : Fin g.vertices → C) :
    factor (withDomains (unaryTypes := u + 1) g δ) M
        (extendedUnaries (appendOne U N) D) σ =
      factor (withDomains (unaryTypes := u) (companionCode u g) δ) M
        (extendedUnaries U D) σ *
      ((roots u g).map (rootedWeight g σ N)).prod := by
  simp only [factor, withDomains, List.map_append, List.prod_append]
  rw [originalUnaries_product g hg (appendOne U N) D σ,
    originalUnaries_product (companionCode u g) (companionCode_valid g hg) U D σ,
    domainOccurrences_product g (appendOne U N) D δ σ,
    domainOccurrences_product (companionCode u g) U D δ σ,
    ordinaryUnary_product g hg U N σ]
  ac_rfl

/-- The printed planar query evaluates the original palette with its
appended typed row-sum unary. -/
theorem query_value
    (M : Fin b → Matrix C C R) (U : Fin u → C → R) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (selected : Fin b) (rootTag leafTag : Fin dt)
    (hB : B selected rootTag leafTag)
    (input : MixedCode) (hinput : EncodedGraph B (appendOne T (· = rootTag)) input) :
    totalEvaluation M (extendedUnaries (appendOne U (unaryTable M D selected leafTag)) D)
        (fun _ => 1) input =
      totalEvaluation M (extendedUnaries U D) (fun _ => 1) (query u selected leafTag input) := by
  have hv := (hinput.planarValid B (appendOne T (· = rootTag))).1
  have hq := query_encodedGraph B T selected rootTag leafTag hB input hinput
  have hqv := (hq.planarValid B T).1
  rw [totalEvaluation_valid _ _ _ _ hv, totalEvaluation_valid _ _ _ _ hqv]
  obtain ⟨raw, hg, δ, _, _, hdecode⟩ := hinput
  rw [encoding.decode_encode] at hdecode
  obtain rfl := Option.some.inj hdecode
  let base := withDomains (unaryTypes := u) (companionCode u raw) δ
  have hbase : base.Valid b (u + dt) :=
    withDomains_valid _ (companionCode_valid raw hg) δ
  have hvs : ∀ v ∈ roots u raw, v < base.vertices :=
    fun v hv => (hg.2 (v, u) (mem_unary_of_mem_roots hv)).1
  simp only [evaluate, Finset.prod_const_one, one_mul]
  let N := unaryTable M D selected leafTag
  change (∑ σ : Fin raw.vertices → C,
      factor (withDomains (unaryTypes := u + 1) raw δ) M
        (extendedUnaries (appendOne U N) D) σ) =
    ∑ σ : Fin (query u selected leafTag (withDomains (unaryTypes := u + 1) raw δ)).vertices → C,
      factor (query u selected leafTag (withDomains (unaryTypes := u + 1) raw δ)) M
        (extendedUnaries U D) σ
  unfold query
  rw [baseCode_withDomains raw hg δ, roots_withDomains]
  rw [compile_sum M U D selected leafTag base hbase (roots u raw) hvs]
  exact Finset.sum_congr rfl fun σ _ => factor_source raw hg δ M U D N σ

end SymPlGH.TypedPendant
