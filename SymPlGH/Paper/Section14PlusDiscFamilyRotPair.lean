module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandCap
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeIdent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotStep

/-! The final pairing of a rotated disc. Its first two groups of letters meet
at the caps, and the remaining letters are the output identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {F : CExpr P.R.signature} {o : ℕ} {ps rs : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐂" => Cat.capPorts ws ps
local notation "𝐑" => Cat.idPorts ws rs
local notation "𝐆" => CExpr.tensor (Cat.idPorts ws []) (.tensor (𝐂) (𝐑))
local notation "𝐃" => CExpr.comp F (𝐆)
local notation "𝐨" => o + leafCount F + 1

private theorem rotPair_zero (Cat : PlusCatalogue P) (ws : WordProgram) (o : ℕ) :
    runSrc (𝐖) (Cat.idPorts ws []) o = [] := by
  simp [PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]

private theorem rotPair_width (hp : ∀ p ∈ ps, (portWordAt (𝐖) p).length = 1) :
    Cat.pLen ws ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [pLen_cons, ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)), PlusCatalogue.plen,
      hp p List.mem_cons_self, List.length_cons, Nat.add_comm]

/-- The target of the disc starts immediately after the caps. -/
theorem rotPair_tgt (F : CExpr P.R.signature) (o : ℕ) (ps : List (ℕ × Bool))
    (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1) (j : ℕ) (hj : j < rs.length) :
    ((runTgt (𝐖) (𝐃) o).map Prod.fst)[j]? = some (𝐨 + leafCount (𝐂) + j,0) := by
  rw [runTgt, runTgt, ← rotPos_ends, rotPair_zero, List.nil_append, runTgt,
    runTgt_capPorts, List.nil_append, ← rotPos_ends, List.getElem?_map,
    wireIdent_src Cat ws rs hr _ j hj]
  rfl

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {vb : ℕ} {a b : ℕ × ℕ}

local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X (𝐖) passes ρ c y

private theorem WireBands.rotPair_at (hw : 𝐛 l (𝐃) o vb) (hact : ∀ t, act t 1 = 1)
    {k : ℕ} (ha : ((runTgt (𝐖) F o).map Prod.fst)[k]? = some a)
    (hb : (((runSrc (𝐖) (𝐂) (𝐨)).map Prod.fst) ++
      ((runSrc (𝐖) (𝐑) (𝐨 + leafCount (𝐂))).map Prod.fst))[k]? = some b) : 𝐰 a b 1 := by
  apply hw.free hact _ ha
  · rw [runSrc, rotPair_zero, List.nil_append, runSrc, List.map_append]
    exact hb
  · simp only [OccFree, rotPos_idFree, rotPos_capFree, Bool.and_self]

private theorem WireBands.rotPair_cap_at (hw : 𝐛 l (𝐃) o vb) (hact : ∀ t, act t 1 = 1)
    {k : ℕ} (ha : ((runTgt (𝐖) F o).map Prod.fst)[k]? = some a)
    (hb : ((runSrc (𝐖) (𝐂) (𝐨)).map Prod.fst)[k]? = some b) : 𝐰 a b 1 := by
  apply hw.rotPair_at hact ha
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]

/-- The first copy of each capped letter is in reverse order. -/
theorem WireBands.rotPair_cap_left (hw : 𝐛 l (𝐃) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ ps, (portWordAt (𝐖) p).length = 1) (i : ℕ) (hi : i < ps.length)
    (ha : ((runTgt (𝐖) F o).map Prod.fst)[ps.length - 1 - i]? = some a) :
    𝐰 a (𝐨 + capSlotBase Cat ws ps i, 0) 1 := by
  obtain ⟨_, _, hx, _, hm, _⟩ := hw.comp_right.tensor_right.tensor_left.bandCap hact hp i hi
  exact (hw.rotPair_cap_at hact ha hx).trans_one_left hm

/-- The second copy is in the original order. -/
theorem WireBands.rotPair_cap_right (hw : 𝐛 l (𝐃) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ ps, (portWordAt (𝐖) p).length = 1) (i : ℕ) (hi : i < ps.length)
    (hb : ((runTgt (𝐖) F o).map Prod.fst)[ps.length + i]? = some b) :
    𝐰 b (𝐨 + capSlotBase Cat ws ps i, 0) 1 := by
  obtain ⟨_, _, _, hx, _, hm⟩ := hw.comp_right.tensor_right.tensor_left.bandCap hact hp i hi
  exact (hw.rotPair_cap_at hact hb hx).trans_one_left hm

/-- Both letters reach the same cap with identity permutation. -/
theorem WireBands.rotPair_cap (hw : 𝐛 l (𝐃) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ ps, (portWordAt (𝐖) p).length = 1) (i : ℕ) (hi : i < ps.length)
    (ha : ((runTgt (𝐖) F o).map Prod.fst)[ps.length - 1 - i]? = some a)
    (hb : ((runTgt (𝐖) F o).map Prod.fst)[ps.length + i]? = some b) :
    𝐰 a (𝐨 + capSlotBase Cat ws ps i, 0) 1 ∧ 𝐰 b (𝐨 + capSlotBase Cat ws ps i, 0) 1 :=
  ⟨hw.rotPair_cap_left hact hp i hi ha, hw.rotPair_cap_right hact hp i hi hb⟩

/-- Each remaining letter reaches the output identity at its place. -/
theorem WireBands.rotPair_id (hw : 𝐛 l (𝐃) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : ∀ p ∈ ps, (portWordAt (𝐖) p).length = 1)
    (hr : ∀ r ∈ rs, (portWordAt (𝐖) r).length = 1) (j : ℕ) (hj : j < rs.length)
    (ha : ((runTgt (𝐖) F o).map Prod.fst)[2 * ps.length + j]? = some a) :
    𝐰 a (𝐨 + leafCount (𝐂) + j, 0) 1 ∧
      ((runTgt (𝐖) (𝐃) o).map Prod.fst)[j]? = some (𝐨 + leafCount (𝐂) + j, 0) := by
  refine ⟨hw.rotPair_at hact ha ?_, rotPair_tgt F o ps hr j hj⟩
  have hl := length_srcLs_capPorts Cat ws ps (𝐨)
  rw [srcLs, rotPair_width hp] at hl
  rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_map, wireIdent_src Cat ws rs hr _ j hj]
  rfl


end SymPlGH.Paper.Section14Record
