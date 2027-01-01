module

public import SymPlGH.Paper.OddMomentCertificateCalcModel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The checks of the symmetry of the shape of the exchangeable wires

Section 43.2, proof of Lemma 43.1: the hypotheses of the library's Lemma 43.1 for the model of the
shape of the exchangeable wires. The relations of exchangeable wires (`Calc.ExRel`) give the checks of
the symmetry of the shape (`Calc.symChecks`): both sides of each of its identities (the snakes, the
exchange of the cups, the adjoints and inverses of the exchanges, and the slides of each wire through
each generator) have the same flat value, hence the same value in the model.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCertificate

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Even.Cert
open scoped BigOperators

/-! ### Normal forms of flat matrices -/

theorem fmul_fid_r' {r n c m : ℕ} {A : FM} (h1 : n = m) (h2 : c = m) : fmul r n c A (fid m) = fbox r c A := by
  subst h1 h2
  funext i j
  simp only [fmul, fbox, fid]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp [h.2]
    · intro k _ hk; simp [hk]
    · intro h'; exact absurd (Finset.mem_range.2 h.2) h'
  · rfl

theorem fmul_fid_l' {r n c m : ℕ} {A : FM} (h1 : r = m) (h2 : n = m) : fmul r n c (fid m) A = fbox r c A := by
  subst h1 h2
  funext i j
  simp only [fmul, fbox, fid]
  split_ifs with h
  · rw [Finset.sum_eq_single i]
    · simp [h.1]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact absurd (Finset.mem_range.2 h.1) h'
  · rfl

theorem fbox_fmul' {r c r' c' n : ℕ} {A B : FM} (h1 : r = r') (h2 : c = c') :
    fbox r c (fmul r' n c' A B) = fmul r' n c' A B := by
  subst h1 h2; exact fbox_of_boxed (boxed_fmul _ _ _ _ _)

theorem fbox_fkron' {r c r₁ c₁ r₂ c₂ : ℕ} {A B : FM} (h1 : r = r₁ * r₂) (h2 : c = c₁ * c₂) :
    fbox r c (fkron r₁ c₁ r₂ c₂ A B) = fkron r₁ c₁ r₂ c₂ A B := by
  subst h1 h2; exact fbox_of_boxed (boxed_fkron _ _ _ _ _ _)

theorem fbox_fadj' {r c r' c' : ℕ} {A : FM} (h1 : r = c') (h2 : c = r') :
    fbox r c (fadj r' c' A) = fadj r' c' A := by
  subst h1 h2; exact fbox_of_boxed (boxed_fadj _ _ _)

theorem fbox_fid' {r c n : ℕ} (h1 : r = n) (h2 : c = n) : fbox r c (fid n) = fid n := by
  subst h1 h2; exact fbox_of_boxed (boxed_fid _)

theorem fkron_fid1_l' {r c : ℕ} {A : FM} : fkron 1 1 r c (fid 1) A = fbox r c A := by
  rw [← fkron_fbox_right, fkron_one_left (boxed_fbox _ _ _)]

theorem fkron_fid1_r' {r c : ℕ} {A : FM} : fkron r c 1 1 A (fid 1) = fbox r c A := by
  rw [← fkron_fbox_left, fkron_one_right (boxed_fbox _ _ _)]

theorem fmul_fbox_l' {r n c n' : ℕ} {A B : FM} (h : n = n') : fmul r n c (fbox r n' A) B = fmul r n c A B := by
  subst h; exact fmul_fbox_left _ _ _ _ _

theorem fmul_fbox_r' {r n c n' : ℕ} {A B : FM} (h : n = n') : fmul r n c A (fbox n' c B) = fmul r n c A B := by
  subst h; exact fmul_fbox_right _ _ _ _ _

/-- Normalises a flat matrix: identity factors, boxes of boxed matrices. -/
syntax "fm_norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| fm_norm $[$loc]?) => `(tactic| simp only [fmul_fid_r', fmul_fid_l', fbox_fmul', fbox_fkron', fbox_fadj',
      fbox_fid', fmul_fbox_l', fmul_fbox_r', fkron_fbox_left, fkron_fbox_right, fadj_fbox, fbox_fbox,
      fkron_fid1_l', fkron_fid1_r', fadj_fid, fkron_fid, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] $[$loc]?)

namespace Calc

variable (K : Calc)

/-! ### Flat values of expressions -/

theorem tval_comp {f g : UTm} {A B C : Word ℕ} {F G : FM} (hf : K.tval f = some (A, B, F))
    (hg : K.tval g = some (B, C, G)) : K.tval (.comp f g) = some (A, C, fmul (K.wsz C) (K.wsz B) (K.wsz A) G F) := by
  simp [tval, hf, hg]

theorem tval_tensor {f g : UTm} {A B A' B' : Word ℕ} {F G : FM} (hf : K.tval f = some (A, B, F))
    (hg : K.tval g = some (A', B', G)) : K.tval (.tensor f g) =
      some (.tensor A A', .tensor B B', fkron (K.wsz B) (K.wsz A) (K.wsz B') (K.wsz A') F G) := by
  simp [tval, hf, hg]

theorem tval_adj {f : UTm} {A B : Word ℕ} {F : FM} (hf : K.tval f = some (A, B, F)) :
    K.tval (.adj f) = some (B, A, fadj (K.wsz B) (K.wsz A) F) := by
  simp [tval, hf]

theorem tval_id {W : Word ℕ} (h : sw W = W) : K.tval (.id W) = some (W, W, fid (K.wsz W)) := by
  simp [tval, h]

theorem tval_assoc {U V W : Word ℕ} (hU : sw U = U) (hV : sw V = V) (hW : sw W = W) :
    K.tval (.assoc U V W) = some (.tensor (.tensor U V) W, .tensor U (.tensor V W),
      fid (K.wsz U * K.wsz V * K.wsz W)) := by
  simp [tval, hU, hV, hW]

theorem tval_assocI {U V W : Word ℕ} (hU : sw U = U) (hV : sw V = V) (hW : sw W = W) :
    K.tval (.assocI U V W) = some (.tensor U (.tensor V W), .tensor (.tensor U V) W,
      fid (K.wsz U * K.wsz V * K.wsz W)) := by
  simp [tval, hU, hV, hW]

theorem tval_luI {U : Word ℕ} (hU : sw U = U) : K.tval (.luI U) = some (U, .tensor .empty U, fid (K.wsz U)) := by
  simp [tval, hU]

theorem tval_ru {U : Word ℕ} (hU : sw U = U) : K.tval (.ru U) = some (.tensor U .empty, U, fid (K.wsz U)) := by
  simp [tval, hU]

theorem sw_l {c : ℕ} (h : c < 2) : sw (.letter c) = .letter c := by rw [sw_letter, if_pos h]

theorem tval_g0 : K.tval (.gen 0) = some (.empty, .tensor (.letter 0) (.letter 1), K.cup false) := rfl

theorem tval_g1 : K.tval (.gen 1) = some (.empty, .tensor (.letter 1) (.letter 0), K.cup true) := rfl

theorem tval_gsw (a b : Bool) : K.tval (.gen (K.ftens.length + 2 + 2 * bnum a + bnum b)) =
    some (.tensor (.letter (bnum a)) (.letter (bnum b)), .tensor (.letter (bnum b)) (.letter (bnum a)),
      K.exch a b) := by
  have h1 : K.ftens.length + 2 + 2 * bnum a + bnum b - 2 - K.ftens.length = 2 * bnum a + bnum b := by omega
  simp only [tval, symGen, show K.ftens.length + 2 + 2 * bnum a + bnum b ≠ 0 by omega,
    show K.ftens.length + 2 + 2 * bnum a + bnum b ≠ 1 by omega, ite_false,
    show ¬ K.ftens.length + 2 + 2 * bnum a + bnum b - 2 < K.ftens.length by omega, dite_false, h1]
  cases a <;> cases b <;> simp [bnum]

theorem wsz_l0 : K.wsz (.letter 0) = K.dX false := rfl
theorem wsz_l1 : K.wsz (.letter 1) = K.dX true := rfl
theorem wsz_e : K.wsz .empty = 1 := rfl
theorem wsz_t (U V : Word ℕ) : K.wsz (.tensor U V) = K.wsz U * K.wsz V := rfl
theorem wsz_lb (a : Bool) : K.wsz (.letter (bnum a)) = K.dX a := by cases a <;> rfl

/-- **Equal flat values give equal values in the model.** -/
theorem tvEq {t₁ t₂ : UTm} {A B : Word ℕ} {F₁ F₂ : FM} (h₁ : K.tval t₁ = some (A, B, F₁))
    (h₂ : K.tval t₂ = some (A, B, F₂)) (hF : fbox (K.wsz B) (K.wsz A) F₁ = fbox (K.wsz B) (K.wsz A) F₂) :
    ∃ (U V : Word K.S) (f : real K.cM.D U ⟶ real K.cM.D V),
      (decT (encT t₁)).bind K.cM.tv = some ⟨U, V, f⟩ ∧ (decT (encT t₂)).bind K.cM.tv = some ⟨U, V, f⟩ := by
  rw [decT_encT, decT_encT, Option.bind_some, Option.bind_some]
  have r₁ := K.rel_tv t₁
  have r₂ := K.rel_tv t₂
  rw [h₁] at r₁
  rw [h₂] at r₂
  rcases e₁ : K.cM.tv t₁ with _ | ⟨U₁, V₁, φ₁⟩ <;> rw [e₁] at r₁
  · exact r₁.elim
  rcases e₂ : K.cM.tv t₂ with _ | ⟨U₂, V₂, φ₂⟩ <;> rw [e₂] at r₂
  · exact r₂.elim
  obtain ⟨a₁, b₁, c₁⟩ := r₁
  obtain ⟨a₂, b₂, c₂⟩ := r₂
  obtain rfl := K.wN_inj (a₁.trans a₂.symm)
  obtain rfl := K.wN_inj (b₁.trans b₂.symm)
  refine ⟨U₁, V₁, φ₁, rfl, ?_⟩
  rw [K.cM.r.read_injective (c₂.trans (hF.symm.trans c₁.symm))]

theorem symPairs_eq : K.calcShape.symPairs = symPairsOf (K.ftens.length + 2) K.calcShape.allSym := by
  rw [Bal.Shape.symPairs, show K.calcShape.symGens.length = K.ftens.length + 2 from calcSym_length K]

/-! ### The snakes, the exchange of the cups, the exchanges -/

theorem snake1_mod (hX : K.ExRel) : ∃ (U V : Word K.S) (f : real K.cM.D U ⟶ real K.cM.D V),
    (decT snake1.1).bind K.cM.tv = some ⟨U, V, f⟩ ∧ (decT snake1.2).bind K.cM.tv = some ⟨U, V, f⟩ := by
  rw [Bal.snake1_eq]
  have l0 := sw_l (c := 0) (by omega)
  have l1 := sw_l (c := 1) (by omega)
  refine K.tvEq (K.tval_comp (K.tval_luI l0) (K.tval_comp (K.tval_tensor K.tval_g0 (K.tval_id l0))
    (K.tval_comp (K.tval_assoc l0 l1 l0) (K.tval_comp (K.tval_tensor (K.tval_id l0) (K.tval_adj K.tval_g1))
      (K.tval_ru l0))))) (K.tval_id l0) ?_
  have h := hX.zig
  simp only [cp, jxL, jx, ad, one, sz_cons, sz_nil, sz_single, ldim] at h
  simp only [wsz_l0, wsz_l1, wsz_e, wsz_t, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at h ⊢
  fm_norm
  rw [h]

theorem snake2_mod (hX : K.ExRel) : ∃ (U V : Word K.S) (f : real K.cM.D U ⟶ real K.cM.D V),
    (decT snake2.1).bind K.cM.tv = some ⟨U, V, f⟩ ∧ (decT snake2.2).bind K.cM.tv = some ⟨U, V, f⟩ := by
  rw [Bal.snake2_eq]
  have l0 := sw_l (c := 0) (by omega)
  have l1 := sw_l (c := 1) (by omega)
  refine K.tvEq (K.tval_comp (K.tval_luI l1) (K.tval_comp (K.tval_tensor K.tval_g1 (K.tval_id l1))
    (K.tval_comp (K.tval_assoc l1 l0 l1) (K.tval_comp (K.tval_tensor (K.tval_id l1) (K.tval_adj K.tval_g0))
      (K.tval_ru l1))))) (K.tval_id l1) ?_
  have h := hX.zag
  simp only [cp, jxL, jx, ad, one, sz_cons, sz_nil, sz_single, ldim] at h
  simp only [wsz_l0, wsz_l1, wsz_e, wsz_t, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at h ⊢
  fm_norm
  rw [h]

theorem exch_mod (hX : K.ExRel) : ∃ (U V : Word K.S) (f : real K.cM.D U ⟶ real K.cM.D V),
    (decT (exchPair (K.ftens.length + 2)).1).bind K.cM.tv = some ⟨U, V, f⟩ ∧
      (decT (exchPair (K.ftens.length + 2)).2).bind K.cM.tv = some ⟨U, V, f⟩ := by
  rw [Bal.exchPair_eq, show swI (K.ftens.length + 2) 0 1 = K.ftens.length + 2 + 2 * bnum false + bnum true from rfl]
  refine K.tvEq (K.tval_comp K.tval_g0 (K.tval_gsw false true)) K.tval_g1 ?_
  have h := hX.cups
  simp only [cp, sz_cons, sz_nil, ldim, Nat.mul_one] at h
  simp only [wsz_t, wsz_lb, wsz_e, wsz_l0, wsz_l1]
  rw [← h]


theorem fadj_eq_of {n m : ℕ} {X Y : FM} (hu : fmul n m n (fadj m n X) X = fid n) (hi : fmul m n m X Y = fid m) :
    fadj m n X = fbox n m Y := by
  have e1 : fadj m n X = fmul n m m (fadj m n X) (fid m) := (fmul_fid_right (boxed_fadj _ _ _)).symm
  rw [e1, ← hi, ← fmul_assoc, hu, fmul_fid_l' rfl rfl]

theorem swap_mod (hX : K.ExRel) {a b : ℕ} (ha : a < 2) (hb : b < 2) {q : List ℕ × List ℕ}
    (hq : q ∈ swapPairs (K.ftens.length + 2) a b) : ∃ (U V : Word K.S) (f : real K.cM.D U ⟶ real K.cM.D V),
      (decT q.1).bind K.cM.tv = some ⟨U, V, f⟩ ∧ (decT q.2).bind K.cM.tv = some ⟨U, V, f⟩ := by
  obtain ⟨a', rfl⟩ : ∃ a' : Bool, a = bnum a' := ⟨decide (a = 1), by interval_cases a <;> rfl⟩
  obtain ⟨b', rfl⟩ : ∃ b' : Bool, b = bnum b' := ⟨decide (b = 1), by interval_cases b <;> rfl⟩
  simp only [swapPairs, List.mem_cons, List.not_mem_nil, or_false] at hq
  have la : sw (.letter (bnum a')) = .letter (bnum a') := sw_l (by cases a' <;> simp [bnum])
  have lb : sw (.letter (bnum b')) = .letter (bnum b') := sw_l (by cases b' <;> simp [bnum])
  have e1 : swI (K.ftens.length + 2) (bnum a') (bnum b') = K.ftens.length + 2 + 2 * bnum a' + bnum b' := rfl
  have e2 : swI (K.ftens.length + 2) (bnum b') (bnum a') = K.ftens.length + 2 + 2 * bnum b' + bnum a' := rfl
  have hu := hX.unitary a' b'
  have hi := hX.invol a' b'
  have hi' := hX.invol b' a'
  simp only [cp, ad, one, sz_cons, sz_nil, ldim, Nat.mul_one] at hu hi hi'
  rcases hq with rfl | rfl
  · rw [Bal.swapPair1_eq, e1, e2]
    refine K.tvEq (K.tval_adj (K.tval_gsw a' b')) (K.tval_gsw b' a') ?_
    simp only [wsz_t, wsz_lb]
    rw [fadj_eq_of hu hi', fbox_fbox]
  · rw [Bal.swapPair2_eq, e1, e2]
    refine K.tvEq (K.tval_comp (K.tval_gsw a' b') (K.tval_gsw b' a'))
      (K.tval_id (W := .tensor (.letter (bnum a')) (.letter (bnum b'))) (by rw [sw_tens, la, lb])) ?_
    simp only [wsz_t, wsz_lb]
    rw [hi]

theorem symGens0_of_idx {k : ℕ} (hk : k < K.calcShape.allSym.length) :
    ∃ t ∈ K.symGens0, K.symGen k = some (decW (wtok t.1), decW (wtok t.2.1), t.2.2) := by
  rw [allSym_length] at hk
  rcases k with _ | _ | i
  · exact ⟨([], [false, true], K.cup false), by simp [symGens0], by rw [decW_wtok, decW_wtok]; rfl⟩
  · exact ⟨([], [true, false], K.cup true), by simp [symGens0], by rw [decW_wtok, decW_wtok]; rfl⟩
  · by_cases hi : i < K.ftens.length
    · refine ⟨K.ftens[i], mem_symGens0_ft K (List.getElem_mem hi), ?_⟩
      simp only [symGen, show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 1 by omega, ite_false,
        show i + 1 + 1 - 2 = i by omega, dif_pos hi]
    · obtain ⟨j, rfl⟩ : ∃ j, i = K.ftens.length + j := ⟨i - K.ftens.length, by omega⟩
      have hj : j < 4 := by omega
      have hs : K.symGen (K.ftens.length + j + 1 + 1) =
          some (.tensor (.letter (j / 2)) (.letter (j % 2)), .tensor (.letter (j % 2)) (.letter (j / 2)),
            K.exch (decide (j / 2 = 1)) (decide (j % 2 = 1))) := by
        simp only [symGen, show K.ftens.length + j + 1 + 1 ≠ 0 by omega, show K.ftens.length + j + 1 + 1 ≠ 1 by omega,
          ite_false, show ¬ K.ftens.length + j + 1 + 1 - 2 < K.ftens.length by omega, dite_false,
          show K.ftens.length + j + 1 + 1 - 2 - K.ftens.length = j by omega, if_pos hj]
      rw [hs]
      interval_cases j
      · exact ⟨_, mem_symGens0_exch K false false, by simp only [decW_wtok]; rfl⟩
      · exact ⟨_, mem_symGens0_exch K false true, by simp only [decW_wtok]; rfl⟩
      · exact ⟨_, mem_symGens0_exch K true false, by simp only [decW_wtok]; rfl⟩
      · exact ⟨_, mem_symGens0_exch K true true, by simp only [decW_wtok]; rfl⟩

theorem sz_map_ex (U : List Bool) : K.sz (U.map Lt.ex) = K.xsz U := rfl

theorem xsz_nil : K.xsz [] = 1 := rfl

theorem xsz_single (c : Bool) : K.xsz [c] = K.dX c := by simp [xsz, sz, ldim]

theorem xsz_cons (c : Bool) (U : List Bool) : K.xsz (c :: U) = K.dX c * K.xsz U := by
  simp [xsz, sz, ldim]

theorem decW_wtok_cons2 (c d : Bool) (U : List Bool) :
    decW (wtok (c :: d :: U)) = .tensor (.letter (bnum c)) (decW (wtok (d :: U))) := by
  rw [decW_wtok, decW_wtok]; rfl

theorem sw_lb (a : Bool) : sw (.letter (bnum a)) = .letter (bnum a) := sw_l (by cases a <;> simp [bnum])

/-- **The passage of a wire through a word** has the flat value of `cthrough`. -/
theorem tval_passT (a : Bool) : ∀ U : List Bool, ∃ P,
    K.tval (passT (bnum a) (K.ftens.length + 2) (decW (wtok U))) =
      some (.tensor (.letter (bnum a)) (decW (wtok U)), .tensor (decW (wtok U)) (.letter (bnum a)), P) ∧
    fbox (K.xsz U * K.dX a) (K.dX a * K.xsz U) P = K.cthrough a (U.map Lt.ex)
  | [] => by
    rw [show decW (wtok []) = .empty by rw [decW_wtok]; rfl]
    refine ⟨_, K.tval_comp (K.tval_ru (sw_lb a)) (K.tval_luI (sw_lb a)), ?_⟩
    simp only [cthrough, one, wsz_t, wsz_lb, wsz_e, xsz_nil, sz_single, ldim, List.map_nil]
    fm_norm
  | [c] => by
    rw [show decW (wtok [c]) = .letter (bnum c) by rw [decW_wtok]; rfl]
    have hp : passT (bnum a) (K.ftens.length + 2) (.letter (bnum c)) = .gen (K.ftens.length + 2 + 2 * bnum a + bnum c) := by
      simp only [passT, show bnum c < 2 by cases c <;> simp [bnum], if_true]
    rw [hp]
    refine ⟨_, K.tval_gsw a c, ?_⟩
    simp only [cthrough, cp, jx, one, pas, List.map_cons, List.map_nil, sz_cons, sz_nil, sz_single, ldim,
      List.cons_append, List.nil_append, xsz_single, Nat.mul_one]
    fm_norm
  | c :: d :: U => by
    obtain ⟨P', hP', hb'⟩ := tval_passT a (d :: U)
    rw [decW_wtok_cons2]
    have hp : passT (bnum a) (K.ftens.length + 2) (.letter (bnum c)) = .gen (K.ftens.length + 2 + 2 * bnum a + bnum c) := by
      simp only [passT, show bnum c < 2 by cases c <;> simp [bnum], if_true]
    have hW := sw_wtok (d :: U)
    have e : passT (bnum a) (K.ftens.length + 2) (.tensor (.letter (bnum c)) (decW (wtok (d :: U)))) =
        .comp (.assocI (.letter (bnum a)) (.letter (bnum c)) (decW (wtok (d :: U))))
          (.comp (.tensor (passT (bnum a) (K.ftens.length + 2) (.letter (bnum c))) (.id (decW (wtok (d :: U)))))
            (.comp (.assoc (.letter (bnum c)) (.letter (bnum a)) (decW (wtok (d :: U))))
              (.comp (.tensor (.id (.letter (bnum c))) (passT (bnum a) (K.ftens.length + 2) (decW (wtok (d :: U)))))
                (.assocI (.letter (bnum c)) (decW (wtok (d :: U))) (.letter (bnum a)))))) := rfl
    rw [e, hp]
    refine ⟨_, K.tval_comp (K.tval_assocI (sw_lb a) (sw_lb c) hW) (K.tval_comp
      (K.tval_tensor (K.tval_gsw a c) (K.tval_id hW)) (K.tval_comp (K.tval_assoc (sw_lb c) (sw_lb a) hW)
        (K.tval_comp (K.tval_tensor (K.tval_id (sw_lb c)) hP') (K.tval_assocI (sw_lb c) hW (sw_lb a))))), ?_⟩
    simp only [wsz_t, wsz_lb, wsz_wtok]
    rw [← fkron_fbox_right (K.dX c) (K.dX c) (K.xsz (d :: U) * K.dX a) (K.dX a * K.xsz (d :: U)), hb']
    rw [show K.cthrough a ((c :: d :: U).map Lt.ex) = K.cp (Lt.ex c :: (d :: U).map Lt.ex ++ [Lt.ex a])
      (Lt.ex c :: Lt.ex a :: (d :: U).map Lt.ex) (Lt.ex a :: Lt.ex c :: (d :: U).map Lt.ex)
      (K.jx [Lt.ex c] [Lt.ex c] ((d :: U).map Lt.ex ++ [Lt.ex a]) (Lt.ex a :: (d :: U).map Lt.ex) (K.one [Lt.ex c])
        (K.cthrough a ((d :: U).map Lt.ex)))
      (K.jx [Lt.ex c, Lt.ex a] [Lt.ex a, Lt.ex c] ((d :: U).map Lt.ex) ((d :: U).map Lt.ex) (K.pas a (Lt.ex c))
        (K.one ((d :: U).map Lt.ex))) from rfl]
    simp only [cp, jx, one, pas, List.cons_append, sz_cons, sz_append, sz_single, sz_nil, ldim, sz_map_ex,
      xsz_cons, Nat.mul_one]
    fm_norm

theorem slide_mod (hX : K.ExRel) {k a : ℕ} (hk : k < K.calcShape.allSym.length) (ha : a < 2) :
    ∃ (U V : Word K.S) (f : real K.cM.D U ⟶ real K.cM.D V),
      (decT (slidePair (K.ftens.length + 2) k a (K.calcShape.allSym.getD k ([], [], 0))).1).bind K.cM.tv =
        some ⟨U, V, f⟩ ∧
      (decT (slidePair (K.ftens.length + 2) k a (K.calcShape.allSym.getD k ([], [], 0))).2).bind K.cM.tv =
        some ⟨U, V, f⟩ := by
  obtain ⟨a', rfl⟩ : ∃ a' : Bool, a = bnum a' := ⟨decide (a = 1), by interval_cases a <;> rfl⟩
  obtain ⟨t, ht, hs⟩ := K.symGens0_of_idx hk
  obtain ⟨F, hF, _, _, _⟩ := K.gen_rel hk
  rw [hs, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hF
  obtain ⟨e1, e2, -⟩ := hF
  have g1 : decW (K.calcShape.allSym.getD k ([], [], 0)).1 = decW (wtok t.1) := e1.symm
  have g2 : decW (K.calcShape.allSym.getD k ([], [], 0)).2.1 = decW (wtok t.2.1) := e2.symm
  rw [Bal.slidePair_eq, g1, g2]
  obtain ⟨PY, hPY, bY⟩ := K.tval_passT a' t.2.1
  obtain ⟨PX, hPX, bX⟩ := K.tval_passT a' t.1
  refine K.tvEq (K.tval_comp (K.tval_tensor (K.tval_id (sw_lb a')) hs) hPY)
    (K.tval_comp hPX (K.tval_tensor hs (K.tval_id (sw_lb a')))) ?_
  simp only [wsz_t, wsz_lb, wsz_wtok]
  rw [← fmul_fbox_left _ _ _ PY, bY, ← fmul_fbox_right _ _ _ _ PX, bX]
  have hm := (hX.moves t ht a').1
  simp only [cp, jxL, jx, one, sz_append, sz_cons, sz_single, sz_nil, ldim, sz_map_ex, Nat.mul_one] at hm
  rw [hm]

/-- **The checks of the symmetry of the shape of the exchangeable wires hold.** -/
theorem symChecks (hX : K.ExRel) : K.calcShape.SymChecks K.calcA := by
  refine Bal.Shape.symChecks_of_model K.cM K.slotsRead (K.calcShape_symShapeOK hX.dim) fun q hq => ?_
  rw [symPairs_eq] at hq
  simp only [symPairsOf, fixedPairs, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.mem_map, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl) | ⟨a, ha, b, hb, hq⟩) | ⟨k, hk, a, ha, rfl⟩
  · exact K.snake1_mod hX
  · exact K.snake2_mod hX
  · exact K.exch_mod hX
  · exact K.swap_mod hX ha hb hq
  · exact K.slide_mod hX hk ha

end Calc

end SymPlGH.Paper.OddMomentCertificate
