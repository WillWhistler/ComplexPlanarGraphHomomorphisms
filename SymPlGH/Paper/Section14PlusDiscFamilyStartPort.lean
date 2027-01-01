module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartSign
public import SymPlGH.Paper.Section14PlusDiscFamilyStartBlocks

/-! Reader variables sit next to positively oriented ports of their own coupons. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record} {D : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 1600000

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐒" => P.R.signature

private theorem portVar_leg {x : ℕ × ℕ} {i : ℕ} (hv : (x, i) ∈ varLetters D 0 0)
    {lg : ℕ → Letter → CExpr 𝐒} (hf : LegForm Cat r.program lg) {a : Letter} {j : ℕ}
    (hl : (x.1, lg j a) ∈ leavesFrom D 0) :
    lg j a ≠ .identity (Cat.leafAddr r.program a, false) ∧
    ((x.1, CExpr.read (P.X.letterOf a)) ∈ leavesFrom D 0 ∨
      (x.1, CExpr.select [P.X.letterOf a]) ∈ leavesFrom D 0) := by
  have hne : lg j a ≠ .identity (Cat.leafAddr r.program a, false) := by
    intro hh
    rw [hh] at hl
    rcases varLetters_leaf D 0 0 x i hv with ⟨_, h, -⟩ | ⟨_, _, h, -, -⟩ <;>
      cases leaf_unique hl h
  refine ⟨hne, ?_⟩
  rcases hf j a with h | h | h
  · exact .inl (h ▸ hl)
  · exact .inr (h ▸ hl)
  · exact (hne h).elim

/-- A variable in a positive disc is adjacent to a coupon whose port has sign +1. -/
theorem disc_var_port (hinj : Cat.LettersApart) (hp : DiscPositive Cat r.program D)
    (ht : CExpr.Typed P.X 𝐖 D [] [])
    (hnc : ∀ (o : ℕ) a, ((o, CExpr.read (P.X.letterOf a)) ∈ leavesFrom D 0 ∨
        (o, CExpr.select [P.X.letterOf a]) ∈ leavesFrom D 0) → a ∈ Cat.letters → Cat.isColour a = false)
    {x : ℕ × ℕ} {i : ℕ} (hv : (x, i) ∈ varLetters D 0 0) :
    x.2 = 1 ∧ ∃ w, DiscOccPort Cat D w 1 ∧ (ReaderBand 𝐖 D 0 x w ∨ ReaderBand 𝐖 D 0 w (x.1, 0)) := by
  suffices h : ∀ {c : CExpr 𝐒}, BlocksOf (P := P) (DiscPositiveBlock Cat r.program) c →
      ∀ {U V : List (Fin P.R.letters)} {vb o : ℕ}, SitsAt Cat r.program D c o →
      CExpr.Typed P.X 𝐖 c U V → (x, i) ∈ varLetters c vb o →
      x.2 = 1 ∧ ∃ w, DiscOccPort Cat D w 1 ∧ (ReaderBand 𝐖 D 0 x w ∨ ReaderBand 𝐖 D 0 w (x.1, 0)) from
    h hp (subAt_self D) ht hv
  intro c hc
  induction hc with
  | identity | cup | cap | table => intro U V vb o hs ht' hv'; simp [varLetters] at hv'
  | comp _ _ ihf ihg =>
    intro U V vb o hs ht' hv'
    obtain ⟨M, hf, hg⟩ := typed_comp_inv ht'
    simp only [varLetters, List.mem_append] at hv'
    exact hv'.elim (ihf hs.comp_left hf) (ihg hs.comp_right hg)
  | tensor _ _ ihf ihg =>
    intro U V vb o hs ht' hv'
    obtain ⟨_, _, _, _, -, -, hf, hg⟩ := typed_tensor_inv ht'
    simp only [varLetters, List.mem_append] at hv'
    exact hv'.elim (ihf hs.tensor_left hf) (ihg hs.tensor_right hg)
  | block hb =>
    intro U V vb o hs ht' hv'
    obtain ⟨lg, k, u, v, h, hpos, rfl⟩ := hb
    unfold PlusCatalogue.wrapOcc at hs ht' hv'
    obtain ⟨M, h₁, h₂⟩ := typed_comp_inv ht'
    obtain ⟨N, h₃, h₄⟩ := typed_comp_inv h₂
    obtain ⟨rfl, rfl⟩ := typed_occ_inv' h₃
    have hin := (typed_readsAt_inv h.2.1 u h.2.2.1 0 h₁).2
    have hout := (typed_readsAt_inv h.2.1 v h.2.2.2 u.length h₄).1
    let q := o + leafCount (Cat.readsAt r.program lg 0 u)
    have hok : (q, CExpr.occ k) ∈ leavesFrom D 0 := hs.comp_right.comp_left.2.1 _ (by simp [q, leavesFrom])
    simp only [varLetters, List.mem_append, List.not_mem_nil, false_or] at hv'
    rcases hv' with hv' | hv'
    · obtain ⟨hx, hxt, -⟩ := readerLeg_ports Cat r.program h.2.1 𝐖 u 0 vb o hv'
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hxt
      have hj' := hj
      rw [List.getElem?_map] at hj'
      obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hj'
      obtain ⟨a, ha, hleaf, hya⟩ := readsAt_tgt Cat r.program lg h.2.1.leafCount u
        (fun b hb => LegForm.tgt_length Cat r.program h.2.1 (h.2.2.1 b hb)) 0 o j hy
      have hal := h.2.2.1 a (List.mem_of_getElem? ha)
      have e : x.1 = o + j := (congrArg Prod.fst hyx).symm.trans
        (h.2.1.letter hal _ _ (Or.inr hya)).1
      have hl : (x.1, lg j a) ∈ leavesFrom D 0 := by
        rw [e]
        exact hs.comp_left.2.1 _ (by simpa only [Nat.zero_add] using hleaf)
      obtain ⟨hne, hr⟩ := portVar_leg hv h.2.1 hl
      have hsigned := hpos.1 j a ha (hnc _ _ hr hal) hne
      have hm : (P.R.signature.input k)[j]? = some (P.X.letterOf a) := by
        rw [hin, List.getElem?_map, ha]; rfl
      obtain ⟨hjlen, -⟩ := List.getElem?_eq_some_iff.mp hm
      refine ⟨hx, (q, j), ⟨k, hok, .inl ⟨_, hm, ?_⟩⟩, .inl ⟨_, _, hs.band, j, hj, ?_⟩⟩
      · simp [orientW_letter hinj hal, hsigned]
      · simp only [runSrc, lettersAt, List.getElem?_map, List.getElem?_range hjlen]
        rfl
    · obtain ⟨hx, -, hxs⟩ := readerLeg_ports Cat r.program h.2.1 𝐖 v u.length _ _ hv'
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hxs
      have hj' := hj
      rw [List.getElem?_map] at hj'
      obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hj'
      obtain ⟨a, ha, hleaf, hya⟩ := readsAt_src Cat r.program lg h.2.1.leafCount v
        (fun b hb => LegForm.src_length Cat r.program h.2.1 (h.2.2.2 b hb)) u.length _ j hy
      have hal := h.2.2.2 a (List.mem_of_getElem? ha)
      have e : x.1 = _ := (congrArg Prod.fst hyx).symm.trans (h.2.1.letter hal _ _ (Or.inl hya)).1
      have hl : (x.1, lg (u.length + j) a) ∈ leavesFrom D 0 := by
        rw [e]
        exact hs.comp_right.comp_right.2.1 _ hleaf
      obtain ⟨hne, hr⟩ := portVar_leg hv h.2.1 hl
      have hsigned := hpos.2 j a ha (hnc _ _ hr hal) hne
      have hm : (P.R.signature.output k)[j]? = some (P.X.letterOf a) := by
        rw [hout, List.getElem?_map, ha]; rfl
      obtain ⟨hjlen, -⟩ := List.getElem?_eq_some_iff.mp hm
      refine ⟨hx, (q, (P.R.signature.input k).length + j), ⟨k, hok, .inr ⟨j, _, rfl, hm, ?_⟩⟩,
        .inr ⟨_, _, hs.comp_right.band, j, ?_, hj⟩⟩
      · simp [orientW_letter hinj hal, hsigned]
      · simp only [runTgt, List.getElem?_map, List.getElem?_range hjlen]
        rfl


end SymPlGH.Paper.Section14Composite
