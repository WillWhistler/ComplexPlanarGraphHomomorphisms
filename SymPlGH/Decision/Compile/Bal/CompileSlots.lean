module

public import SymPlGH.Decision.Compile.Bal.CompileBase

/-!
# The map tests, unitarity and isometry as formulas

Section 43 (the maps are intertwiners, and the identity between two different presentations
must itself pass the map test if used) and Lemma 43.2 (unitary passages, isometries `e_{il}`). In a model
whose flat matrices are the values of the symbolic matrices: the map tests of all matrices of the list
used as maps (`Shape.slotsF`, `Model.slotsRead_iff`), the unitarity of the swaps and passages
(`Shape.unitF`, `Model.unitary_iff`) and the isometry of the decompositions (`Shape.isoF`,
`Model.isometric_iff`) are finite lists of formulas.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The flat code of the remainder with remainder code `k`. -/
def rcodeN (k : ℕ) : ℕ := s.rcode (s.odec k)

/-- Every remainder code is at most the number of codes. -/
theorem rcodeN_le (k : ℕ) : s.rcodeN k ≤ s.ncode := Shape.rcode_le _

/-- Decoding a remainder code `k ≤ nrem` and coding again gives `k`. -/
theorem ocode_odec {k : ℕ} (h : k ≤ s.nrem) : s.ocode (s.odec k) = k := by
  unfold odec
  split_ifs with h0 h1
  · simp [ocode, h0]
  · simp only [ocode]; omega
  · omega

/-- Coding an optional remainder and decoding again gives it back. -/
theorem odec_ocode (i : Option s.Rem) : s.odec (s.ocode i) = i := by
  cases i with
  | none => rfl
  | some l => simp [ocode, odec, l.isLt]

/-- The code of an optional remainder is at most the number of remainders. -/
theorem ocode_le (i : Option s.Rem) : s.ocode i ≤ s.nrem := by
  cases i with
  | none => simp [ocode]
  | some l => simp only [ocode]; omega

/-- The formulas of the map tests. -/
def slotsF : List RFormula :=
  ((List.range s.nsym).flatMap fun a => (List.range s.nsym).map fun b =>
    s.slotF Ms [a + 1, b + 1] [b + 1, a + 1] (s.swapIdx a b)) ++
  ((List.range s.nsym).flatMap fun a => (List.range s.nrem).map fun l =>
    s.slotF Ms [a + 1, s.nsym + l + 1] [s.nsym + l + 1, a + 1] (s.passIdx a l)) ++
  ((s.bmaps.filter fun b => decide (b.1 ≤ s.nrem) && decide (b.2.1 ≤ s.nrem)).map fun b =>
    s.slotF Ms ([s.rcodeN b.1] ++ s.sl (s.canonS b.2.2.1)) [s.rcodeN b.2.1] b.2.2.2) ++
  ((List.range (s.nrem + 1)).flatMap fun k => (List.range s.nrem).flatMap fun l =>
    (s.eblk k l).map fun x =>
      s.slotF Ms [s.rcodeN k, s.nsym + l + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1)) x.2.2) ++
  (s.allSym.map fun g => s.slotF Ms (s.sl (s.canonS g.1)) (s.sl (s.canonS g.2.1)) g.2.2) ++
  (s.catGens.map fun g => s.slotF Ms (s.gl' (s.canonG g.1)) (s.gl' (s.canonG g.2.1)) g.2.2)

/-- Unitarity of a symbolic map `lX → lY`. -/
def unitaryAt (lX lY : List ℕ) (F : SM) : RFormula :=
  andF [s.eqAt lX lX (s.scomp lX lY lX (s.sadj lX lY F) F) (s.sP Ms lX),
    s.eqAt lY lY (s.scomp lY lX lY F (s.sadj lX lY F)) (s.sP Ms lY)]

/-- The formulas of the unitarity of the swaps and passages. -/
def unitF : List RFormula :=
  ((List.range s.nsym).flatMap fun a => (List.range s.nsym).map fun b =>
    s.unitaryAt Ms [a + 1, b + 1] [b + 1, a + 1] (Ms (s.swapIdx a b))) ++
  ((List.range s.nsym).flatMap fun a => (List.range s.nrem).map fun l =>
    s.unitaryAt Ms [a + 1, s.nsym + l + 1] [s.nsym + l + 1, a + 1] (Ms (s.passIdx a l)))

/-- The formulas of the isometry of the decompositions. -/
def isoF : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => (List.range s.nrem).map fun l =>
    s.eqAt [s.rcodeN k, s.nsym + l + 1] [s.rcodeN k, s.nsym + l + 1]
      (sumS (s.csz [s.rcodeN k, s.nsym + l + 1]) (s.csz [s.rcodeN k, s.nsym + l + 1])
        ((s.eblk k l).map fun x =>
          s.scomp [s.rcodeN k, s.nsym + l + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1))
            [s.rcodeN k, s.nsym + l + 1]
            (s.sadj [s.rcodeN k, s.nsym + l + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1)) (Ms x.2.2))
            (Ms x.2.2)))
      (s.sP Ms [s.rcodeN k, s.nsym + l + 1])

end Shape

macro_rules
  | `(tactic| inner_codes) => `(tactic| ((try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil,
      Shape.inner_singleton, Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Shape.scode_le_ncode,
      Shape.gc_le_ncode, Shape.inner_sl, Shape.inner_gl, Shape.inner_rl, Shape.rcodeN_le, Nat.zero_le, and_self,
      and_true, true_and] at *) <;>
      (try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil, Shape.inner_singleton,
        Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Shape.scode_le_ncode, Shape.gc_le_ncode,
        Shape.inner_sl, Shape.inner_gl, Shape.inner_rl, Shape.rcodeN_le, Nat.zero_le, and_self, and_true,
        true_and, *]) <;> done))

/-- A sum of flat matrices all boxed at `r × c` is boxed at `r × c`. -/
theorem boxed_list_sum {r c : ℕ} (l : List FM) (h : ∀ F ∈ l, Boxed r c F) : Boxed r c l.sum := by
  induction l with
  | nil => exact boxed_zero r c
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun F hF => h F (by simp [hF]))

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- A slot check holds exactly when its formula holds at the stored matrices. -/
theorem slotOK_iff' (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {X Y : M.C} {lX lY : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hneX : lX ≠ []) (hneY : lY ≠ []) (k : ℕ)
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) :
    M.SlotOK X Y k ↔ (s.slotF Ms lX lY k).Holds y := by
  rw [← M.slotOK_iff hM hX hY hneX hneY k iX iY, SlotOK, hX, hY, M.szL_r iX, M.szL_r iY]

/-- The letter list of an optional remainder is the one-letter list of its code. -/
theorem rl_eq (i : Option s.Rem) : s.rl i = [s.rcodeN (s.ocode i)] := by
  simp [Shape.rl, Shape.rcodeN, s.odec_ocode]

/-- A property holds for all optional remainders exactly when the corresponding coded property
    holds for all codes up to the number of remainders. -/
theorem forall_rem_iff {P : Option s.Rem → Prop} {Q : ℕ → Prop} (h : ∀ i, P i ↔ Q (s.ocode i)) :
    (∀ i, P i) ↔ ∀ k ∈ List.range (s.nrem + 1), Q k := by
  constructor
  · intro hP k hk
    have hk' : k ≤ s.nrem := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
    rw [← s.ocode_odec hk']; exact (h _).1 (hP _)
  · intro hQ i; exact (h i).2 (hQ _ (List.mem_range.2 (Nat.lt_succ_of_le (s.ocode_le i))))

/-- A map whose read matrix is the value of `F` is unitary exactly when the unitarity formula of
    `F` holds. -/
theorem isUnitary_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {X Y : M.C} {lX lY : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hneX : lX ≠ []) (hneY : lY ≠ []) {f : X ⟶ Y} {F : SM}
    (hF : SM.eval y F = M.r.read f) (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) :
    IsUnitary M.d f ↔ ∀ φ ∈ [s.unitaryAt Ms lX lY F], φ.Holds y := by
  simp only [List.mem_singleton, forall_eq, Shape.unitaryAt, holds_andF, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, IsUnitary]
  rw [M.eq_iff_holds hX hX (M.eval_scomp hX hY hX hF (M.eval_sadj hX hY hF)) (M.eval_sP_id hM hX hneX),
    M.eq_iff_holds hY hY (M.eval_scomp hY hX hY (M.eval_sadj hX hY hF) hF) (M.eval_sP_id hM hY hneY)]

/-- The letter list of two symmetric letters is their shifted codes. -/
theorem ol_DD (a b : s.Sym) : M.r.ol (M.D a ⊗ M.D b) = [a.val + 1, b.val + 1] := by
  rw [M.r.ol_tensor, M.ol_D, M.ol_D]; rfl

/-- The letter list of a symmetric letter followed by a remainder letter is their shifted codes. -/
theorem ol_DR (a : s.Sym) (l : s.Rem) : M.r.ol (M.D a ⊗ M.R l) = [a.val + 1, s.nsym + l.val + 1] := by
  rw [M.r.ol_tensor, M.ol_D, M.ol_R]; rfl

/-- The letter list of a remainder letter followed by a symmetric letter is their shifted codes. -/
theorem ol_RD (a : s.Sym) (l : s.Rem) : M.r.ol (M.R l ⊗ M.D a) = [s.nsym + l.val + 1, a.val + 1] := by
  rw [M.r.ol_tensor, M.ol_D, M.ol_R]; rfl

/-- The letter list of a remainder tensored with a remainder letter is the code of the remainder
    followed by the code of the letter. -/
theorem ol_remR (i : Option s.Rem) (l : s.Rem) :
    M.r.ol (rem M.R i ⊗ M.R l) = [s.rcodeN (s.ocode i), s.nsym + l.val + 1] := by
  rw [M.r.ol_tensor, M.ol_rem, M.ol_R, Shape.rcodeN, s.odec_ocode]; rfl

/-- All swap slots pass exactly when all swap slot formulas hold. -/
theorem slots_swap_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ a b : s.Sym, M.SlotOK (M.D a ⊗ M.D b) (M.D b ⊗ M.D a) (s.swapIdx a b)) ↔
      ∀ φ ∈ (List.range s.nsym).flatMap (fun a => (List.range s.nsym).map fun b =>
        s.slotF Ms [a + 1, b + 1] [b + 1, a + 1] (s.swapIdx a b)), φ.Holds y := by
  have e := fun (a b : s.Sym) => M.slotOK_iff' hM (M.ol_DD a b) (M.ol_DD b a) (by simp) (by simp)
    (s.swapIdx a b)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro h φ ⟨a, ha, b, hb, rfl⟩
    exact (e ⟨a, ha⟩ ⟨b, hb⟩).1 (h _ _)
  · intro h a b
    exact (e a b).2 (h _ ⟨a, a.isLt, b, b.isLt, rfl⟩)

/-- All passage slots pass exactly when all passage slot formulas hold. -/
theorem slots_pass_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ (a : s.Sym) (l : s.Rem), M.SlotOK (M.D a ⊗ M.R l) (M.R l ⊗ M.D a) (s.passIdx a l)) ↔
      ∀ φ ∈ (List.range s.nsym).flatMap (fun a => (List.range s.nrem).map fun l =>
        s.slotF Ms [a + 1, s.nsym + l + 1] [s.nsym + l + 1, a + 1] (s.passIdx a l)), φ.Holds y := by
  have e := fun (a : s.Sym) (l : s.Rem) => M.slotOK_iff' hM (M.ol_DR a l) (M.ol_RD a l) (by simp)
    (by simp) (s.passIdx a l)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro h φ ⟨a, ha, l, hl, rfl⟩
    exact (e ⟨a, ha⟩ ⟨l, hl⟩).1 (h _ _)
  · intro h a l
    exact (e a l).2 (h _ ⟨a, a.isLt, l, l.isLt, rfl⟩)

/-- All slots of the listed maps `b` pass exactly when their slot formulas hold. -/
theorem slots_bmap_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ b ∈ s.bmaps, ∀ (i j : Option s.Rem), b.1 = s.ocode i → b.2.1 = s.ocode j →
      M.SlotOK (normal M.R M.D i (s.canonS b.2.2.1)) (rem M.R j) b.2.2.2) ↔
      ∀ φ ∈ (s.bmaps.filter fun b => decide (b.1 ≤ s.nrem) && decide (b.2.1 ≤ s.nrem)).map (fun b =>
        s.slotF Ms ([s.rcodeN b.1] ++ s.sl (s.canonS b.2.2.1)) [s.rcodeN b.2.1] b.2.2.2), φ.Holds y := by
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro h φ ⟨b, ⟨hb, h1, h2⟩, rfl⟩
    have := h b hb (s.odec b.1) (s.odec b.2.1) (s.ocode_odec h1).symm (s.ocode_odec h2).symm
    rwa [M.slotOK_iff' hM (M.ol_normal _ _) (M.ol_rem _) (by simp [Shape.rl]) (by simp)] at this
  · intro h b hb i j hi hj
    have hφ := h _ ⟨b, ⟨hb, hi ▸ s.ocode_le i, hj ▸ s.ocode_le j⟩, rfl⟩
    rw [M.slotOK_iff' hM (M.ol_normal _ _) (M.ol_rem _) (by simp [Shape.rl]) (by simp)]
    have e1 : s.rl i = [s.rcodeN b.1] := by rw [hi, rl_eq]
    have e2 : [s.rcode j] = [s.rcodeN b.2.1] := by rw [hj, Shape.rcodeN, s.odec_ocode]
    rw [e1, e2]
    exact hφ

/-- All block slots pass exactly when all block slot formulas hold. -/
theorem slots_block_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ (i : Option s.Rem) (l : s.Rem), ∀ x ∈ s.eblk (s.ocode i) l.val,
      M.SlotOK (rem M.R i ⊗ M.R l) (normal M.R M.D (s.odec x.1) (s.canonS x.2.1)) x.2.2) ↔
      ∀ φ ∈ (List.range (s.nrem + 1)).flatMap (fun k => (List.range s.nrem).flatMap fun l =>
        (s.eblk k l).map fun x =>
          s.slotF Ms [s.rcodeN k, s.nsym + l + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1)) x.2.2),
        φ.Holds y := by
  refine (forall_rem_iff (P := fun i => ∀ (l : s.Rem), ∀ x ∈ s.eblk (s.ocode i) l.val,
      M.SlotOK (rem M.R i ⊗ M.R l) (normal M.R M.D (s.odec x.1) (s.canonS x.2.1)) x.2.2)
    (Q := fun k => ∀ (l : s.Rem), ∀ x ∈ s.eblk k l.val,
    (s.slotF Ms [s.rcodeN k, s.nsym + l.val + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1)) x.2.2).Holds y)
    fun i => forall_congr' fun l => forall₂_congr fun x _ =>
      M.slotOK_iff' hM (M.ol_remR i l) (M.ol_normal _ _) (by simp) (by simp [Shape.rl]) x.2.2).trans ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro h φ ⟨k, hk, l, hl, x, hx, rfl⟩
    exact h k hk ⟨l, hl⟩ x hx
  · intro h k hk l x hx
    exact h _ ⟨k, hk, l.val, l.isLt, x, hx, rfl⟩

/-- All symmetric slots pass exactly when their slot formulas hold. -/
theorem slots_sym_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ g ∈ s.allSym, M.SlotOK (real M.D (s.canonS g.1)) (real M.D (s.canonS g.2.1)) g.2.2) ↔
      ∀ φ ∈ s.allSym.map (fun g => s.slotF Ms (s.sl (s.canonS g.1)) (s.sl (s.canonS g.2.1)) g.2.2),
        φ.Holds y := by
  simp only [List.mem_map]
  constructor
  · rintro h φ ⟨g, hg, rfl⟩
    exact (M.slotOK_iff' hM (M.ol_real _) (M.ol_real _) (s.sl_ne _) (s.sl_ne _) _).1 (h g hg)
  · intro h g hg
    exact (M.slotOK_iff' hM (M.ol_real _) (M.ol_real _) (s.sl_ne _) (s.sl_ne _) _).2 (h _ ⟨g, hg, rfl⟩)

/-- All category generator slots pass exactly when their slot formulas hold. -/
theorem slots_cat_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ g ∈ s.catGens, M.SlotOK (real (gl M.R M.D) (s.canonG g.1)) (real (gl M.R M.D) (s.canonG g.2.1))
      g.2.2) ↔
      ∀ φ ∈ s.catGens.map (fun g => s.slotF Ms (s.gl' (s.canonG g.1)) (s.gl' (s.canonG g.2.1)) g.2.2),
        φ.Holds y := by
  simp only [List.mem_map]
  constructor
  · rintro h φ ⟨g, hg, rfl⟩
    exact (M.slotOK_iff' hM (M.ol_greal _) (M.ol_greal _) (s.gl_ne _) (s.gl_ne _) _).1 (h g hg)
  · intro h g hg
    exact (M.slotOK_iff' hM (M.ol_greal _) (M.ol_greal _) (s.gl_ne _) (s.gl_ne _) _).2 (h _ ⟨g, hg, rfl⟩)

/-- **The map tests are formulas.** -/
theorem slotsRead_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    M.SlotsRead ↔ ∀ φ ∈ s.slotsF Ms, φ.Holds y := by
  simp only [Shape.slotsF, List.mem_append, or_imp, forall_and]
  rw [← M.slots_swap_iff hM, ← M.slots_pass_iff hM, ← M.slots_bmap_iff hM, ← M.slots_block_iff hM,
    ← M.slots_sym_iff hM, ← M.slots_cat_iff hM]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
  · rintro ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- The stored matrix at a swap index is the reading of the swap of matching data. -/
theorem eval_swapM (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches)
    (a b : s.Sym) : SM.eval y (Ms (s.swapIdx a b)) = M.r.read (Dt.P.swap a b) := by
  rw [hM, hS.swap]

/-- The stored matrix at a passage index is the reading of the passage of matching data. -/
theorem eval_passM (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches)
    (a : s.Sym) (l : s.Rem) : SM.eval y (Ms (s.passIdx a l)) = M.r.read (Dt.P.remPass a l) := by
  rw [hM, hS.remPass]

/-- **Unitarity of the swaps and passages is a list of formulas.** -/
theorem unitary_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) :
    Dt.P.Unitary M.d ↔ ∀ φ ∈ s.unitF Ms, φ.Holds y := by
  have e₁ := fun (a b : s.Sym) => M.isUnitary_iff hM (M.ol_DD a b) (M.ol_DD b a) (by simp) (by simp)
    (M.eval_swapM hM hS a b)
  have e₂ := fun (a : s.Sym) (l : s.Rem) => M.isUnitary_iff hM (M.ol_DR a l) (M.ol_RD a l) (by simp)
    (by simp) (M.eval_passM hM hS a l)
  simp only [List.mem_singleton, forall_eq] at e₁ e₂
  simp only [Shape.unitF, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    LetterPassages.Unitary]
  constructor
  · rintro ⟨h₁, h₂⟩ φ (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, l, hl, rfl⟩)
    · exact (e₁ ⟨a, ha⟩ ⟨b, hb⟩).1 (h₁ _ _)
    · exact (e₂ ⟨a, ha⟩ ⟨l, hl⟩).1 (h₂ _ _)
  · intro h
    exact ⟨fun a b => (e₁ a b).2 (h _ (Or.inl ⟨a, a.isLt, b, b.isLt, rfl⟩)),
      fun a l => (e₂ a l).2 (h _ (Or.inr ⟨a, a.isLt, l, l.isLt, rfl⟩))⟩

/-- If two lists are related entrywise and related members have equal images, the mapped lists are
    equal. -/
theorem map_eq_of_forall₂ {α β γ : Type*} {R : α → β → Prop} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, R a b → f a = g b) →
      l₁.map f = l₂.map g
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, H => by simp only [List.map_cons, H _ _ h, map_eq_of_forall₂ t H]

/-- The blocks of matching data form an isometry list exactly when the isometry formula of the
    shape holds. -/
theorem isoList_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches)
    (i : Option s.Rem) (l : s.Rem) : IsIsometryList M.d (Dt.E.blocks i l) ↔
      (s.eqAt [s.rcodeN (s.ocode i), s.nsym + l.val + 1] [s.rcodeN (s.ocode i), s.nsym + l.val + 1]
        (sumS (s.csz [s.rcodeN (s.ocode i), s.nsym + l.val + 1]) (s.csz [s.rcodeN (s.ocode i), s.nsym + l.val + 1])
          ((s.eblk (s.ocode i) l.val).map fun x =>
            s.scomp [s.rcodeN (s.ocode i), s.nsym + l.val + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1))
              [s.rcodeN (s.ocode i), s.nsym + l.val + 1]
              (s.sadj [s.rcodeN (s.ocode i), s.nsym + l.val + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1))
                (Ms x.2.2)) (Ms x.2.2)))
        (s.sP Ms [s.rcodeN (s.ocode i), s.nsym + l.val + 1])).Holds y := by
  have hX := M.ol_remR i l
  refine M.eq_iff_holds hX hX ?_ (M.eval_sP_id hM hX (by simp))
  rw [eval_sumS, map_list_sum, List.map_map, List.map_map, fbox_of_boxed]
  · congr 1
    refine (map_eq_of_forall₂ (hS.blocks i l) fun x e hxe => ?_).symm
    obtain ⟨k, V, φ⟩ := x
    obtain ⟨h1, h2, h3⟩ := hxe
    dsimp only at h1 h2 h3 ⊢
    subst h1 h2
    have hr : SM.eval y (Ms e.2.2) = M.r.read φ := by rw [hM, h3]
    exact (M.eval_scomp hX (M.ol_normal _ _) hX hr (M.eval_sadj hX (M.ol_normal _ _) hr)).symm
  · exact boxed_list_sum _ fun F hF => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hF
      simp only [Function.comp_apply, Shape.scomp, eval_mulS]
      exact boxed_fmul _ _ _ _ _

/-- **Isometry of the decompositions is a list of formulas.** -/
theorem isometric_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) :
    Dt.E.Isometric M.d ↔ ∀ φ ∈ s.isoF Ms, φ.Holds y := by
  refine (forall_rem_iff (Q := fun k => ∀ l : s.Rem, (s.eqAt [s.rcodeN k, s.nsym + l.val + 1]
      [s.rcodeN k, s.nsym + l.val + 1]
      (sumS (s.csz [s.rcodeN k, s.nsym + l.val + 1]) (s.csz [s.rcodeN k, s.nsym + l.val + 1])
        ((s.eblk k l.val).map fun x =>
          s.scomp [s.rcodeN k, s.nsym + l.val + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1))
            [s.rcodeN k, s.nsym + l.val + 1]
            (s.sadj [s.rcodeN k, s.nsym + l.val + 1] ([s.rcodeN x.1] ++ s.sl (s.canonS x.2.1)) (Ms x.2.2))
            (Ms x.2.2)))
      (s.sP Ms [s.rcodeN k, s.nsym + l.val + 1])).Holds y)
    fun i => forall_congr' fun l => M.isoList_iff hM hS i l).trans ?_
  simp only [Shape.isoF, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro h φ ⟨k, hk, l, hl, rfl⟩
    exact h k hk ⟨l, hl⟩
  · intro h k hk l
    exact h _ ⟨k, hk, l, l.isLt, rfl⟩

end Model

end SymPlGH.Decision.Compile.Bal
