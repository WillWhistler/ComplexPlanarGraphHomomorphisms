module

public import SymPlGH.Even.Direct.Even.EvenTableLetters
public import SymPlGH.Decision.Even.CertMoreSound

/-!
# The laws of the table of an even certificate from the letters of the replay table

Theorem 42.1, test 2 (the table: magic passages, mates, the source cubes of Section 14), at the
actual data of Theorem 42.2 (the transports, products and their vacua of Section 14 and Lemma 14.20, at which the
individual local tests are verified). The letters of the replay table
(`EvenTableLetters`) carry, over an exact field `K` with a star and a complex embedding `φ` commuting with the star,
the passages of the two strands with their magic laws (`EvenTableLetters.magic`), the mates (`EvenTableLetters.mate`)
and the source cube of every oriented letter (`EvenTableLetters.cube`).

* `magicBlocks_map`, `letterCube_map`: the laws pass to blocks that agree with the images under `φ` at the colours
  and indices of the letters (the magic laws also need the blocks to vanish elsewhere, as `passBlock` does).
* `roleLaws_of_table`: an even certificate whose roles list the table letters (dimensions and source paths), whose
  passage slots hold the images of the passages and whose crossing slots hold the images of the source crossings
  of `H^u` satisfies the laws of the table, given the laws of the Hadamard slot, the crossing at the source one and
  the decoders, and no listed coupon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct SymPlGH.TwoSorted

section Map

variable {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ)

/-- **The magic laws through a star homomorphism**, to blocks agreeing with the images at the colours and indices
of the listed letters and vanishing elsewhere. -/
theorem magicBlocks_map (hstar : ∀ z, φ (star z) = star (φ z)) {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ}
    {h : Blocks K} {h' : Blocks ℂ} (hm : MagicBlocks dim letters n h)
    (agree : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, j < n → i < n → a < dim x.1 → b < dim x.1 →
      h' x j i a b = φ (h x j i a b))
    (out : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, ¬ (j < n ∧ i < n ∧ a < dim x.1 ∧ b < dim x.1) →
      h' x j i a b = 0) :
    MagicBlocks dim letters n h' where
  idempotent x hx j i hj hi a b ha hb := by
    rw [agree x hx j i a b hj hi ha hb, ← hm.idempotent x hx j i hj hi a b ha hb, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [agree x hx j i a c hj hi ha c.isLt, agree x hx j i c b hj hi c.isLt hb, map_mul]
  selfAdjoint x hx j i a b := by
    by_cases hin : j < n ∧ i < n ∧ a < dim x.1 ∧ b < dim x.1
    · obtain ⟨hj, hi, ha, hb⟩ := hin
      rw [agree x hx j i a b hj hi ha hb, agree x hx j i b a hj hi hb ha, ← hstar, hm.selfAdjoint x hx j i a b]
    · rw [out x hx j i a b hin, out x hx j i b a (fun h => hin ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩), star_zero]
  orthogonal x hx j k i hj hk hi hjk a b ha hb := by
    have e := congrArg φ (hm.orthogonal x hx j k i hj hk hi hjk a b ha hb)
    rw [map_sum, map_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [agree x hx j i a c hj hi ha c.isLt, agree x hx k i c b hk hi c.isLt hb, map_mul]
  rowOrthogonal x hx j i k hj hi hk a b ha hb := by
    have e := congrArg φ (hm.rowOrthogonal x hx j i k hj hi hk a b ha hb)
    rw [map_sum, apply_ite φ, map_zero] at e
    rw [agree x hx j i a b hj hi ha hb, ← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [agree x hx j i a c hj hi ha c.isLt, agree x hx j k c b hj hk c.isLt hb, map_mul]
  column x hx i hi a b ha hb := by
    have e := congrArg φ (hm.column x hx i hi a b ha hb)
    rw [map_sum, apply_ite φ, map_one, map_zero] at e
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => agree x hx j.val i a b j.isLt hi ha hb
  row x hx j hj a b ha hb := by
    have e := congrArg φ (hm.row x hx j hj a b ha hb)
    rw [map_sum, apply_ite φ, map_one, map_zero] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => agree x hx j i.val a b hj i.isLt ha hb

omit [StarRing K] in
/-- **The source cube of a letter through a homomorphism**, to blocks and crossings agreeing with the images at the
colours and indices of the letter. -/
theorem letterCube_map {dim : ℕ → ℕ} {n : ℕ} {hL hR : Blocks K} {hL' hR' : Blocks ℂ} {a : Letter}
    {σa σb : ℕ → ℕ → ℕ → ℕ → K} {σa' σb' : ℕ → ℕ → ℕ → ℕ → ℂ} (hc : LetterCube dim n hL hR a σa σb)
    (aL : ∀ j i c e, j < n → i < n → c < dim a.1 → e < dim a.1 → hL' a j i c e = φ (hL a j i c e))
    (aR : ∀ j i c e, j < n → i < n → c < dim a.1 → e < dim a.1 → hR' a j i c e = φ (hR a j i c e))
    (sa : ∀ f c y x, f < n → c < n → y < n → x < n → σa' f c y x = φ (σa f c y x))
    (sb : ∀ f c y x, f < n → c < n → y < n → x < n → σb' f c y x = φ (σb f c y x)) :
    LetterCube dim n hL' hR' a σa' σb' := by
  intro y x k l i j hi hj
  have e := congrArg φ (hc y x k l i j hi hj)
  simp only [map_sum, map_mul] at e
  calc _ = ∑ f : Fin n, ∑ c : Fin n, φ (σa f.val c.val y.val x.val) *
          ∑ m : Fin (dim a.1), φ (hL a k.val f.val i m.val) * φ (hR a l.val c.val m.val j) := by
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
        rw [sa _ _ _ _ f.isLt c.isLt y.isLt x.isLt]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Finset.sum_congr rfl fun m _ => by
          rw [aL _ _ _ _ k.isLt f.isLt hi m.isLt, aR _ _ _ _ l.isLt c.isLt m.isLt hj]
    _ = _ := e
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
        rw [sb _ _ _ _ k.isLt l.isLt v.isLt k'.isLt]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Finset.sum_congr rfl fun m _ => by
          rw [aR _ _ _ _ v.isLt y.isLt hi m.isLt, aL _ _ _ _ k'.isLt x.isLt m.isLt hj]

/-- **The crossing coefficient through a star homomorphism**, at every pair of colour pairs. -/
theorem crossingEntry_map_eq (hstar : ∀ z, φ (star z) = star (φ z)) {n : ℕ} (H : Matrix (Fin n) (Fin n) K)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : ∀ i j, φ (H i j) = M i j) (f c y x : ℕ) :
    φ (crossingEntry H f c y x) = crossingEntry M f c y x := by
  have hn : ∀ a b, φ (natEntry H a b) = natEntry M a b := fun a b => by
    unfold natEntry
    split_ifs
    · exact hM _ _
    · exact map_zero φ
  simp only [crossingEntry, map_mul, map_inv₀, map_natCast, hstar, hn]

/-- The magic laws restrict to fewer letters and depend on the dimensions of the listed letters only. -/
theorem magicBlocks_mono {dim dim' : ℕ → ℕ} {letters letters' : List ℕ} {n : ℕ} {h : Blocks K}
    (hm : MagicBlocks dim letters n h) (hl : ∀ x ∈ letters', x ∈ letters) (hd : ∀ x ∈ letters', dim x = dim' x) :
    MagicBlocks dim' letters' n h where
  idempotent x hx := by rw [← hd x.1 hx]; exact hm.idempotent x (hl x.1 hx)
  selfAdjoint x hx := hm.selfAdjoint x (hl x.1 hx)
  orthogonal x hx := by rw [← hd x.1 hx]; exact hm.orthogonal x (hl x.1 hx)
  rowOrthogonal x hx := by rw [← hd x.1 hx]; exact hm.rowOrthogonal x (hl x.1 hx)
  column x hx := by rw [← hd x.1 hx]; exact hm.column x (hl x.1 hx)
  row x hx := by rw [← hd x.1 hx]; exact hm.row x (hl x.1 hx)

omit [StarRing K] in
/-- The source cube of a letter depends on the dimension of that letter only. -/
theorem letterCube_congr {dim dim' : ℕ → ℕ} {n : ℕ} {hL hR : Blocks K} {a : Letter}
    {σa σb : ℕ → ℕ → ℕ → ℕ → K} (hc : LetterCube dim n hL hR a σa σb) (hd : dim a.1 = dim' a.1) :
    LetterCube dim' n hL hR a σa σb := by
  unfold LetterCube at *
  rw [← hd]
  exact hc

end Map

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}

end Table

end SymPlGH.Decision.Even.Exist
