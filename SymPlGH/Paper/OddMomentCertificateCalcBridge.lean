module

public import SymPlGH.Paper.OddMomentCertificateCalcShape

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of diagram expressions in the model and as flat matrices

Section 43.2, proof of Lemma 43.1. The value of a diagram expression in the model of the shape of the
exchangeable wires (`Model.tv`) and its value as a flat matrix (`Calc.tval`) agree: both are defined
or neither is, between the same words, and the reading of the first is the second, cut to its box
(`Calc.rel_tv`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Even.Cert
open scoped BigOperators

namespace Calc

variable (K : Calc)

/-- **Agreement of a value in the model with a flat value.** -/
def Rel : Option (Σ U V : Word K.S, real K.cM.D U ⟶ real K.cM.D V) → Option (Word ℕ × Word ℕ × FM) → Prop
  | none, none => True
  | some ⟨U, V, φ⟩, some (A, B, F) => wN U = A ∧ wN V = B ∧ K.cM.r.read φ = fbox (K.wsz B) (K.wsz A) F
  | _, _ => False

theorem allSym_eq : K.calcShape.allSym = K.calcSym ++ K.calcShape.swapGens := rfl

theorem swapGens_eq : K.calcShape.swapGens =
    [(encW (.tensor (.letter 0) (.letter 0)), encW (.tensor (.letter 0) (.letter 0)), 5),
     (encW (.tensor (.letter 0) (.letter 1)), encW (.tensor (.letter 1) (.letter 0)), 6),
     (encW (.tensor (.letter 1) (.letter 0)), encW (.tensor (.letter 0) (.letter 1)), 7),
     (encW (.tensor (.letter 1) (.letter 1)), encW (.tensor (.letter 1) (.letter 1)), 8)] := rfl

theorem calcSym_length : K.calcSym.length = K.ftens.length + 2 := by simp [calcSym]

theorem allSym_length : K.calcShape.allSym.length = K.ftens.length + 6 := by
  rw [allSym_eq, List.length_append, calcSym_length, swapGens_eq]; rfl

theorem read_base {g : List ℕ × List ℕ × ℕ} (hg : g ∈ K.calcShape.allSym) :
    K.cM.r.read (K.cM.base g) = K.calcShape.mat K.calcA g.2.2 :=
  K.cM.read_ofR (K.slotsRead.symGen g hg).2.2

theorem sw_encW_pair (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    sw (decW (encW (.tensor (.letter a) (.letter b)))) = .tensor (.letter a) (.letter b) := by
  rw [decW_encW]; simp [sw, Bal.wdec, ha, hb]

/-- The listed generators: the flat value of each, between its words, is its listed matrix. -/
theorem gen_rel {k : ℕ} (hk : k < K.calcShape.allSym.length) :
    ∃ F, K.symGen k = some (decW (K.calcShape.gen k).1, decW (K.calcShape.gen k).2.1, F) ∧
      K.calcShape.mat K.calcA (K.calcShape.gen k).2.2 =
        fbox (K.wsz (decW (K.calcShape.gen k).2.1)) (K.wsz (decW (K.calcShape.gen k).1)) F ∧
      sw (decW (K.calcShape.gen k).1) = decW (K.calcShape.gen k).1 ∧
      sw (decW (K.calcShape.gen k).2.1) = decW (K.calcShape.gen k).2.1 := by
  rw [allSym_length] at hk
  have hgen : K.calcShape.gen k = (K.calcSym ++ K.calcShape.swapGens).getD k ([], [], 0) := rfl
  rcases k with _ | _ | i
  · refine ⟨K.cup false, rfl, ?_, sw_wtok _, sw_wtok _⟩
    show fbox (K.dX false * K.dX true) 1 (K.cup false) = _
    rfl
  · refine ⟨K.cup true, rfl, ?_, sw_wtok _, sw_wtok _⟩
    show fbox (K.dX true * K.dX false) 1 (K.cup true) = _
    rfl
  · by_cases hi : i < K.ftens.length
    · have hg : K.calcShape.gen (i + 2) = (wtok (K.ft i).1, wtok (K.ft i).2.1, 9 + i) := by
        rw [hgen, calcSym, List.cons_append, List.cons_append, List.getD_cons_succ, List.getD_cons_succ,
          List.getD_append _ _ _ _ (by simpa using hi), getD_range_map _ _ _ hi]
      rw [hg]
      refine ⟨(K.ft i).2.2, ?_, ?_, sw_wtok _, sw_wtok _⟩
      · simp only [symGen, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega, ite_false,
          show i + 2 - 2 = i by omega, dif_pos hi]
        rw [ft, List.getD_eq_getElem _ _ hi]
      · rw [wsz_wtok, wsz_wtok, Bal.Shape.mat, (rows_ft K hi).1, (rows_ft K hi).2]
        congr 1
        simp only [calcA, show 9 + i ≠ 0 by omega, show 9 + i ≠ 1 by omega, show 9 + i ≠ 2 by omega,
          show 9 + i ≠ 3 by omega, show 9 + i ≠ 4 by omega, show ¬ 9 + i < 9 by omega, ite_false,
          show 9 + i - 9 = i by omega]
    · obtain ⟨j, rfl⟩ : ∃ j, i = K.ftens.length + j := ⟨i - K.ftens.length, by omega⟩
      have hj : j < 4 := by omega
      have hg : K.calcShape.gen (K.ftens.length + j + 2) = K.calcShape.swapGens.getD j ([], [], 0) := by
        rw [hgen, calcSym, List.cons_append, List.cons_append, List.getD_cons_succ, List.getD_cons_succ,
          List.getD_append_right _ _ _ _ (by simp)]
        simp
      have hs : K.symGen (K.ftens.length + j + 2) = if K.ftens.length + j + 2 - 2 - K.ftens.length < 4 then
          some (.tensor (.letter (j / 2)) (.letter (j % 2)), .tensor (.letter (j % 2)) (.letter (j / 2)),
            K.exch (decide (j / 2 = 1)) (decide (j % 2 = 1))) else none := by
        simp only [symGen, show K.ftens.length + j + 2 ≠ 0 by omega, show K.ftens.length + j + 2 ≠ 1 by omega,
          ite_false, show ¬ K.ftens.length + j + 2 - 2 < K.ftens.length by omega, dite_false,
          show K.ftens.length + j + 2 - 2 - K.ftens.length = j by omega]
      rw [hs, hg, if_pos (by omega)]
      have hA : ∀ m, 5 ≤ m → m < 9 → K.calcA m = K.exch (decide ((m - 5) / 2 = 1)) (decide ((m - 5) % 2 = 1)) := by
        intro m h1 h2
        simp only [calcA, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega,
          show m ≠ 4 by omega, if_pos h2, ite_false]
      interval_cases j
      · refine ⟨_, rfl, ?_, sw_encW_pair 0 0 (by omega) (by omega), sw_encW_pair 0 0 (by omega) (by omega)⟩
        rw [swapGens_eq]; show fbox _ _ (K.calcA 5) = _; rw [hA 5 (by omega) (by omega)]; rfl
      · refine ⟨_, rfl, ?_, sw_encW_pair 0 1 (by omega) (by omega), sw_encW_pair 1 0 (by omega) (by omega)⟩
        rw [swapGens_eq]; show fbox _ _ (K.calcA 6) = _; rw [hA 6 (by omega) (by omega)]; rfl
      · refine ⟨_, rfl, ?_, sw_encW_pair 1 0 (by omega) (by omega), sw_encW_pair 0 1 (by omega) (by omega)⟩
        rw [swapGens_eq]; show fbox _ _ (K.calcA 7) = _; rw [hA 7 (by omega) (by omega)]; rfl
      · refine ⟨_, rfl, ?_, sw_encW_pair 1 1 (by omega) (by omega), sw_encW_pair 1 1 (by omega) (by omega)⟩
        rw [swapGens_eq]; show fbox _ _ (K.calcA 8) = _; rw [hA 8 (by omega) (by omega)]; rfl

theorem symGen_none {k : ℕ} (hk : ¬ k < K.calcShape.allSym.length) : K.symGen k = none := by
  rw [allSym_length] at hk
  simp only [symGen, show k ≠ 0 by omega, show k ≠ 1 by omega, ite_false,
    show ¬ k - 2 < K.ftens.length by omega, dite_false, show ¬ k - 2 - K.ftens.length < 4 by omega]

theorem fbox_fid_eq {n m : ℕ} (h : n = m) : fbox n m (fid m) = fid m := by subst h; exact fbox_fid_self n

theorem fbox_fid_eq2 {n m : ℕ} (h : m = n) : fbox m n (fid n) = fid n := by subst h; exact fbox_fid_self m

theorem fbox_fid_gen {n m k : ℕ} (h1 : n = k) (h2 : m = k) : fbox n m (fid k) = fid k := by
  subst h1 h2; exact fbox_fid_self _

/-- **The value of an expression in the model is its flat value.** -/
theorem rel_tv : ∀ e : UTm, K.Rel (K.cM.tv e) (K.tval e)
  | .id W => by
    refine ⟨K.wN_wS W, K.wN_wS W, ?_⟩
    rw [read_id' K.cM_triv, osz_real, wN_wS, fbox_fid_self]
  | .comp f g => by
    have hf := rel_tv f
    have hg := rel_tv g
    simp only [Model.tv, tval]
    generalize K.cM.tv f = o₁ at hf ⊢
    generalize K.tval f = p₁ at hf ⊢
    generalize K.cM.tv g = o₂ at hg ⊢
    generalize K.tval g = p₂ at hg ⊢
    rcases o₁ with _ | ⟨U, V, φ⟩ <;> rcases p₁ with _ | ⟨A, B, F⟩ <;> simp only [Rel] at hf
    · rcases o₂ with _ | ⟨V', W, ψ⟩ <;> rcases p₂ with _ | ⟨B', C, G⟩ <;> trivial
    · obtain ⟨rfl, rfl, hφ⟩ := hf
      rcases o₂ with _ | ⟨V', W, ψ⟩ <;> rcases p₂ with _ | ⟨B', C, G⟩ <;> simp only [Rel] at hg
      · trivial
      · obtain ⟨rfl, rfl, hψ⟩ := hg
        by_cases hV : V = V'
        · subst hV
          simp only [dite_true, if_true]
          refine ⟨rfl, rfl, ?_⟩
          simp only [eqToHom_refl, Category.id_comp]
          rw [read_comp' K.cM_triv, hφ, hψ, osz_real, osz_real, osz_real, fmul_fbox_left, fmul_fbox_right,
            fbox_of_boxed (boxed_fmul _ _ _ _ _)]
        · have hB : ¬ wN V = wN V' := fun h => hV (K.wN_inj h)
          simp only [hV, dite_false, hB, if_false]
          trivial
  | .tensor f g => by
    have hf := rel_tv f
    have hg := rel_tv g
    simp only [Model.tv, tval]
    generalize K.cM.tv f = o₁ at hf ⊢
    generalize K.tval f = p₁ at hf ⊢
    generalize K.cM.tv g = o₂ at hg ⊢
    generalize K.tval g = p₂ at hg ⊢
    rcases o₁ with _ | ⟨U, V, φ⟩ <;> rcases p₁ with _ | ⟨A, B, F⟩ <;> simp only [Rel] at hf
    · rcases o₂ with _ | ⟨V', W, ψ⟩ <;> rcases p₂ with _ | ⟨B', C, G⟩ <;> trivial
    · obtain ⟨rfl, rfl, hφ⟩ := hf
      rcases o₂ with _ | ⟨U', V', ψ⟩ <;> rcases p₂ with _ | ⟨A', B', G⟩ <;> simp only [Rel] at hg
      · trivial
      · obtain ⟨rfl, rfl, hψ⟩ := hg
        refine ⟨rfl, rfl, ?_⟩
        rw [read_tensor' K.cM_triv, hφ, hψ, osz_real, osz_real, osz_real, osz_real, fkron_fbox_left,
          fkron_fbox_right]
        exact (fbox_of_boxed (boxed_fkron _ _ _ _ _ _)).symm
  | .adj f => by
    have hf := rel_tv f
    simp only [Model.tv, tval]
    generalize K.cM.tv f = o₁ at hf ⊢
    generalize K.tval f = p₁ at hf ⊢
    rcases o₁ with _ | ⟨U, V, φ⟩ <;> rcases p₁ with _ | ⟨A, B, F⟩ <;> simp only [Rel] at hf
    · trivial
    · obtain ⟨rfl, rfl, hφ⟩ := hf
      refine ⟨rfl, rfl, ?_⟩
      show FlatCat.read K.cM.r (K.cM.d.adjoint φ) = _
      rw [K.cM.r.read_adjoint, hφ]
      show fadj (K.cM.r.osz (real K.cM.D V)) (K.cM.r.osz (real K.cM.D U)) _ = _
      rw [osz_real, osz_real, fadj_fbox, fbox_of_boxed (boxed_fadj _ _ _)]
  | .assoc U V W => by
    refine ⟨by simp [wN, wN_wS], by simp [wN, wN_wS], ?_⟩
    rw [read_assoc_hom K.cM_triv]
    simp only [osz_tensor' K.cM_triv, osz_real, wN_wS, wsz]
    rw [show K.wsz (sw U) * (K.wsz (sw V) * K.wsz (sw W)) = K.wsz (sw U) * K.wsz (sw V) * K.wsz (sw W) by ring,
      fbox_fid_self]
  | .assocI U V W => by
    refine ⟨by simp [wN, wN_wS], by simp [wN, wN_wS], ?_⟩
    rw [read_assoc_inv K.cM_triv]
    simp only [osz_tensor' K.cM_triv, osz_real, wN_wS, wsz]
    rw [show K.wsz (sw U) * (K.wsz (sw V) * K.wsz (sw W)) = K.wsz (sw U) * K.wsz (sw V) * K.wsz (sw W) by ring,
      fbox_fid_self]
  | .lu U => by
    refine ⟨by simp [wN, wN_wS], by simp [wN, wN_wS], ?_⟩
    rw [read_leftUnitor_hom K.cM_triv, osz_real, wN_wS]
    exact (fbox_fid_gen (by first | rfl | simp [wsz]) (by first | rfl | simp [wsz])).symm
  | .luI U => by
    refine ⟨by simp [wN, wN_wS], by simp [wN, wN_wS], ?_⟩
    rw [read_leftUnitor_inv K.cM_triv, osz_real, wN_wS]
    exact (fbox_fid_gen (by first | rfl | simp [wsz]) (by first | rfl | simp [wsz])).symm
  | .ru U => by
    refine ⟨by simp [wN, wN_wS], by simp [wN, wN_wS], ?_⟩
    rw [read_rightUnitor_hom K.cM_triv, osz_real, wN_wS]
    exact (fbox_fid_gen (by first | rfl | simp [wsz]) (by first | rfl | simp [wsz])).symm
  | .ruI U => by
    refine ⟨by simp [wN, wN_wS], by simp [wN, wN_wS], ?_⟩
    rw [read_rightUnitor_inv K.cM_triv, osz_real, wN_wS]
    exact (fbox_fid_gen (by first | rfl | simp [wsz]) (by first | rfl | simp [wsz])).symm
  | .gen k => by
    simp only [Model.tv, tval]
    by_cases hk : k < K.calcShape.allSym.length
    · obtain ⟨F, hF, hm, h1, h2⟩ := K.gen_rel hk
      rw [if_pos hk, hF]
      refine ⟨?_, ?_, ?_⟩
      · rw [Bal.Shape.canonS, ← Bal.Shape.wS, wN_wS, h1]
      · rw [Bal.Shape.canonS, ← Bal.Shape.wS, wN_wS, h2]
      · rw [read_base K (K.calcShape.gen_mem hk), hm]
    · rw [if_neg hk, symGen_none K hk]; trivial

end Calc

end SymPlGH.Paper.OddMomentCertificate
