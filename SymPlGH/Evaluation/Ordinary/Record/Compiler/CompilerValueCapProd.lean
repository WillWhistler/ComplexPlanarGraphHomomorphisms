module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCaps
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge

/-!
# The factor of the caps as a product over the outgoing legs

Lemma 17.26 (the tree), Theorem 17.23. A cap order emptying the word of legs closes, at
each cap, the two legs of one off-tree edge; exactly one of them is outgoing. So the factor of the
caps is the product over the outgoing legs `k` of `[class of k = class of τ k]`
(`capFactor_doneAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {𝕜 : Type} [CommRing 𝕜] {n : ℕ} (c₀ : Fin n) {steps : List WalkStep}

/-- The factor of one leg: at an outgoing leg, whether its class is that of its mate. -/
def legFactor (steps : List WalkStep) (cls : ℕ → Fin n) (j : ℕ) : 𝕜 :=
  if outN steps j = true then (if cls j = cls (tauN steps j) then 1 else 0) else 1

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

omit hv in
/-- The `τ` partner of a leg step is a leg step. -/
theorem tauN_leg2 {a : ℕ} (ha : a < steps.length) (hta : tagAt steps a = 2) :
    tauN steps a < steps.length ∧ tagAt steps (tauN steps a) = 2 := by
  obtain ⟨k', hk', hne, ht2, he', -⟩ := hl a ha hta
  rw [tauN_leg hl ha hta hk' ht2 hne.symm he']
  exact ⟨hk', ht2⟩

omit hv hl in
/-- For a duplicate-free list, `x` lies in the list with the adjacent entries at `i` and `i + 1`
    erased iff it lies in the list and differs from both erased entries. -/
theorem mem_eraseIdx_eraseIdx {J : List ℕ} (hnd : J.Nodup) {i : ℕ} (hi : i + 1 < J.length) (x : ℕ) :
    x ∈ (J.eraseIdx i).eraseIdx i ↔ x ∈ J ∧ x ≠ J[i] ∧ x ≠ J[i + 1] := by
  have hsplit : J = J.take i ++ J[i] :: J[i + 1] :: J.drop (i + 2) := by
    have hd : J.drop i = J[i] :: J[i + 1] :: J.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rw [← hd, List.take_append_drop]
  rw [eraseIdx_eraseIdx]
  have hnd' := hnd
  rw [hsplit] at hnd'
  rw [List.nodup_append] at hnd'
  obtain ⟨-, hnd2, hdisj⟩ := hnd'
  have hnd3 := List.nodup_cons.mp hnd2
  have hnd4 := List.nodup_cons.mp hnd3.2
  constructor
  · intro hx
    rcases List.mem_append.mp hx with hx | hx
    · refine ⟨List.mem_of_mem_take hx, fun e => ?_, fun e => ?_⟩
      · exact hdisj _ hx _ (by rw [e]; exact List.mem_cons_self) rfl
      · exact hdisj _ hx _ (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl
    · refine ⟨List.mem_of_mem_drop hx, fun e => ?_, fun e => ?_⟩
      · exact hnd3.1 (e ▸ List.mem_cons_of_mem _ hx)
      · exact hnd4.1 (e ▸ hx)
  · rintro ⟨hx, h1, h2⟩
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · simp only [List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact absurd hx h1
      · exact absurd hx h2
      · exact List.mem_append_right _ hx

/-- **The factor of the caps over a list of legs closed under the edge mate.** -/
theorem capFactor_of_capRun (cls : ℕ → Fin n) :
    ∀ (caps J : List ℕ) (word : List (ℕ × VertexCode)), J.Nodup →
      (∀ j ∈ J, j < steps.length ∧ tagAt steps j = 2) → (∀ j ∈ J, tauN steps j ∈ J) →
      word.map Prod.fst = J.map (edgeAt steps) → capRun word caps = some [] →
      capFactor (𝕜 := 𝕜) c₀ (J.map fun j => (edgeAt steps j, outN steps j)) caps (J.map cls) =
        (J.map (legFactor steps cls)).prod
  | [], J, word, _, _, _, hw, hrun => by
    have : word = [] := by simpa [capRun] using hrun
    subst this
    have : J = [] := by simpa using hw.symm
    subst this; rfl
  | e :: rest, J, word, hnd, hJ, hτ, hw, hrun => by
    simp only [capRun] at hrun
    cases hcs : capStep word e with
    | none => rw [hcs] at hrun; simp at hrun
    | some w' =>
      rw [hcs, Option.bind_some] at hrun
      have hidx : word.findIdx (fun x => x.1 = e) = J.findIdx (fun j => edgeAt steps j = e) := by
        have := congrArg (fun l => l.findIdx (fun x => decide (x = e))) hw
        simp only [List.findIdx_map] at this
        exact this
      have hidx' : (J.map fun j => (edgeAt steps j, outN steps j)).findIdx (fun x => x.1 = e) =
          J.findIdx (fun j => edgeAt steps j = e) := by
        rw [List.findIdx_map]; rfl
      set i := J.findIdx (fun j => edgeAt steps j = e) with hi
      unfold capStep at hcs
      simp only [hidx] at hcs
      split at hcs
      · rename_i x hx
        split_ifs at hcs with hc
        cases hcs
        have hi1 : i + 1 < J.length := by
          have := (List.getElem?_eq_some_iff.mp hx).1
          have hlenw : word.length = J.length := by simpa using congrArg List.length hw
          omega
        have hiJ : i < J.length := by omega
        have he1 : edgeAt steps J[i] = e := by
          have := List.findIdx_getElem (p := fun j => decide (edgeAt steps j = e)) (xs := J)
            (w := hiJ)
          simpa using this
        have he2 : edgeAt steps J[i + 1] = e := by
          have h1 := congrArg (fun l => l[i + 1]?) hw
          simp only [List.getElem?_map, hx, List.getElem?_eq_getElem hi1, Option.map_some,
            Option.some.injEq] at h1
          rw [← h1]; exact hc.1
        have hne : J[i] ≠ J[i + 1] := by
          intro h
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          omega
        have hmi := hJ _ (List.getElem_mem hiJ)
        have hmi1 := hJ _ (List.getElem_mem hi1)
        have htau := tauN_leg hl hmi.1 hmi.2 hmi1.1 hmi1.2 hne (he2.trans he1.symm)
        have htau' : tauN steps J[i + 1] = J[i] := by
          rw [← htau]; exact (tauN_spec hv hl hmi.1).2.2
        have hopp : outN steps J[i + 1] = !outN steps J[i] := by
          rw [← htau, outN_tauN hv hl hmi.1]
        have hmem := mem_eraseIdx_eraseIdx hnd hi1
        have ih := capFactor_of_capRun cls rest ((J.eraseIdx i).eraseIdx i) _
          (((List.eraseIdx_sublist _ _).trans (List.eraseIdx_sublist _ _)).nodup hnd)
          (fun j hj => hJ j ((hmem j).mp hj).1)
          (fun j hj => by
            obtain ⟨hjJ, hj1, hj2⟩ := (hmem j).mp hj
            refine (hmem _).mpr ⟨hτ j hjJ, fun h => hj2 ?_, fun h => hj1 ?_⟩
            · rw [← htau, ← h, (tauN_spec hv hl (hJ j hjJ).1).2.2]
            · rw [← htau', ← h, (tauN_spec hv hl (hJ j hjJ).1).2.2])
          (by rw [map_eraseIdx', map_eraseIdx', hw, ← map_eraseIdx', ← map_eraseIdx']) hrun
        simp only [capFactor, hidx']
        rw [← map_eraseIdx', ← map_eraseIdx', ← map_eraseIdx', ← map_eraseIdx', ih]
        have hperm : J.Perm (J[i] :: J[i + 1] :: (J.eraseIdx i).eraseIdx i) := by
          have hd : J.drop i = J[i] :: J[i + 1] :: J.drop (i + 2) := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
          rw [eraseIdx_eraseIdx]
          conv_lhs => rw [← List.take_append_drop i J, hd]
          exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
        rw [(hperm.map _).prod_eq]
        simp only [List.map_cons, List.prod_cons]
        have hgi : (J.map cls).getD i c₀ = cls J[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiJ]
        have hgi1 : (J.map cls).getD (i + 1) c₀ = cls J[i + 1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
        rw [hgi, hgi1]
        unfold legFactor
        rw [htau, htau', hopp]
        cases outN steps J[i]
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, one_mul]
          by_cases h : cls J[i] = cls J[i + 1]
          · simp [h]
          · simp [h, Ne.symm h]
        · simp
      · simp at hcs

end SymPlGH.Evaluation.Ordinary.TypedRecord
