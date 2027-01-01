module

public import SymPlGH.Paper.Section14PlusDiscC1Key
public import SymPlGH.Paper.Section14PlusDiscInstance
public import SymPlGH.Paper.Section14PlusC1TableProgram

/-!
# The pieces of a key of Rule 1 from members of a family of local matrices (proof of Lemma 14.36)

The map `c1Fm` of a key of Rule 1 reads the local tensor `Λ'` only through its local matrix at the labels of the local
label. Replacing that local matrix by a matrix `Lm l` gives the map `c1FmM`; where the local matrix is a multiple of
`Lm l`, the map is the same multiple (`c1Fm_eq_smul_c1FmM`). So, when every local matrix is a nonzero multiple of
`Lm l`, the pieces of the key are those read off `c1FmM` (`c1KeyPieces_eq_sym`), symbolically the list
`c1KeySymM` of the codes of the local labels and the numbers, stations and directions of the holes, and the code of
the line computed by the chain is that of `c1FmM` (`c1ChainLine_eq_M`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

variable {r : ℕ} (dir : Fin r → M.PRow) (topC : Fin r → R.Perms)
  (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  {Λs : Type} (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
  (condOf : Λs → (Fin (decodeArr S l₀ t₀).2.2.holes → Fin r) → Prop)

set_option hygiene false in
local notation "𝐤" => (decodeArr S l₀ t₀).2.2.holes

variable (Lm : Λs → M.LMat)

/-- **The map of a key of Rule 1 at a matrix in place of the local matrix of `Λ'`.** -/
def c1FmM (l : Λs) (κ : Fin 𝐤 → Fin r) : MultilinearMap (RingHom.id L.K) (fun _ : Fin 𝐤 => M.PRow) M.PRow :=
  if h : condOf l κ ∧ holeCountR (itemsL l) = 𝐤 then
    (compPL (M := M) (T.word (decodeArr S l₀ t₀).1 (leftLift T.σ (decodeArr S l₀ t₀).1 ρ)) (Lm l)).compMultilinearMap
      ((c1MapRedS ML T mat A readers hreaders
          (rTree T hreaders act (tailL l) ρ 1 1 c (c1ItemsK dir topC l₀ t₀ itemsL l κ))).2.domDomCongr
        (finCongr (by rw [c1MapRedS_rTree_fst, c1ItemsK, holeCountR_setHolesF, h.2])))
  else 0

variable {ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf Lm}

/-- **Where the local matrix of `Λ'` at the labels of `l` is a multiple of `Lm l`, the map of the key is the same
multiple of the map at `Lm`.** -/
theorem c1Fm_eq_smul_c1FmM {l : Λs} {a : L.K}
    (hl : ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' (μΛF l) 1 1) = a • Lm l)
    (κ : Fin 𝐤 → Fin r) :
    c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ =
      a • c1FmM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm l κ := by
  unfold c1Fm c1FmM
  split_ifs
  · rw [hl, compPL_smul]
    rfl
  · rw [smul_zero]

variable (ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm) in
/-- **The symbolic pieces of a key of Rule 1 at the matrices `Lm`**: for every good local label and directions, the
code of the local label and, for every hole, its number, its station and its direction. -/
def c1KeySymM [Fintype Λs] (encL : Λs → ℕ) : List C1SymPiece :=
  (((Finset.univ : Finset (Λs × (Fin 𝐤 → Fin r))).toList.filter fun p =>
      decide ((c1FmM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm p.1 p.2
        fun j => dir (p.2 j)) ≠ 0)).map fun p =>
    (encL p.1, List.ofFn fun j =>
      ((j : ℕ), (((c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL p.1 p.2 j).getD c : Fin M.blocks) : ℕ),
        ((p.2 j : Fin r) : ℕ))))

/-- **The pieces of a key of Rule 1 are the pieces of its symbolic pieces at the matrices `Lm`**, when every local
matrix is a nonzero multiple of `Lm l` and the index maps factor through the codes. -/
theorem c1KeyPieces_eq_sym [Fintype Λs]
    (hLm : ∀ l, ∃ a : L.K, a ≠ 0 ∧
      ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' (μΛF l) 1 1) = a • Lm l)
    (encL : Λs → ℕ) (idxL' : ℕ → ℕ) (idxD' : ℕ × ℕ × ℕ → ℕ) :
    c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (fun l => idxL' (encL l))
        (fun j b κ => idxD' ((j : ℕ), (b : ℕ), (κ : ℕ))) =
      (c1KeySymM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm encL).map
        (c1SymPiece idxL' idxD') := by
  have hne : ∀ (p : Λs × (Fin 𝐤 → Fin r)),
      (c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf p.1 p.2 fun j => dir (p.2 j)) ≠ 0 ↔
      (c1FmM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm p.1 p.2 fun j => dir (p.2 j)) ≠ 0 := by
    intro p
    obtain ⟨a, ha, hl⟩ := hLm p.1
    rw [c1Fm_eq_smul_c1FmM hl, FunLike.coe_smul, Pi.smul_apply, smul_ne_zero_iff_right ha]
  unfold c1KeyPieces c1KeySymM
  rw [List.map_map]
  have hf : (Finset.univ : Finset (Λs × (Fin 𝐤 → Fin r))).toList.filter (fun p =>
      decide ((c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf p.1 p.2
        fun j => dir (p.2 j)) ≠ 0)) =
      (Finset.univ : Finset (Λs × (Fin 𝐤 → Fin r))).toList.filter (fun p =>
      decide ((c1FmM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm p.1 p.2
        fun j => dir (p.2 j)) ≠ 0)) :=
    List.filter_congr fun p _ => by simp only [decide_eq_decide]; exact hne p
  rw [hf]
  apply List.map_congr_left
  intro p _
  simp [c1SymPiece, List.map_ofFn, Function.comp_def]

variable [NeZero r]

variable (ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm) in
/-- **The code of the line computed by the chain at the matrices `Lm`.** -/
def c1ChainLineM (l : Λs) (cs : Fin 𝐤 → Fin M.blocks → Fin r) : Fin r :=
  dirCode L.K dir (c1FmM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm l
    (c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL l cs)
    fun j => dir (c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL l cs j))

/-- **The code of the line computed by the chain is that at the matrices `Lm`**, where the local matrix at the labels
of `l` is a nonzero multiple of `Lm l`. -/
theorem c1ChainLine_eq_M {l : Λs} {a : L.K} (ha : a ≠ 0)
    (hl : ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' (μΛF l) 1 1) = a • Lm l)
    (cs : Fin 𝐤 → Fin M.blocks → Fin r) :
    c1ChainLine ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l cs =
      c1ChainLineM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL condOf Lm l cs := by
  unfold c1ChainLine c1ChainLineM
  rw [c1Fm_eq_smul_c1FmM hl, FunLike.coe_smul, Pi.smul_apply]
  exact dirCode_smul (K := L.K) (dir := dir) (ha := ha) _

end SymPlGH.Paper.Section14Record
