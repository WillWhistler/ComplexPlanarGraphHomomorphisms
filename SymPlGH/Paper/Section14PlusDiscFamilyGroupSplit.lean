module

public import SymPlGH.Paper.Section14PlusDiscFamilyGroupPre
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14PlusDiscLetterMapCover

/-!
# The source lookup for the two windows of the initial identity of a placed cup
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {pos q : List Step} {w : Word} {oT oD n : ℕ} {cD f' : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap cD

variable {pos' q' : List Step} {w' : Word} {ps₁ ps₂ ps : List (ℕ × Bool)} {k : ℕ}

local notation "𝐈" => Cat.idPorts r.program ps₁
local notation "𝐉" => Cat.idPorts r.program ps₂
local notation "𝐂" => Cat.cupPorts r.program ps
local notation "𝐋" => (CExpr.tensor 𝐈 (.tensor 𝐂 𝐉))

/-- The two identity windows skip the entire flattened cup, even at an empty side. -/
theorem letterMapD'_split
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (heL : (pos, w, (q, oT, LetterPart.idents [n] 0 (some k))) ∈ 𝐄)
    (heR : (pos', w', (q', oT, LetterPart.idents [n] k none)) ∈ 𝐄)
    (hbaseL : compressedBase cD (pos ++ q) 0 = oD)
    (hbaseR : compressedBase cD (pos' ++ q') 0 = oD + leafCount 𝐈 + leafCount 𝐂)
    (hone₁ : ∀ p ∈ ps₁, (portWordAt 𝐖 p).length = 1)
    (hone₂ : ∀ p ∈ ps₂, (portWordAt 𝐖 p).length = 1)
    (hk : k = ps₁.length) (hn : n = ps₁.length + ps₂.length) {j : ℕ} (hj : j < n) :
    ((runSrc 𝐖 𝐋 oD)[j]?).map Prod.fst = some (𝐌 (oT, j)) := by
  have hl : (runSrc 𝐖 𝐈 oD).length = ps₁.length := by
    rw [wireIdents_length]
    suffices ∀ xs, (∀ p ∈ xs, (portWordAt 𝐖 p).length = 1) →
        (portLens 𝐖 xs).sum = xs.length from this ps₁ hone₁
    intro xs h
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨hp,hxs⟩ := List.forall_mem_cons.mp h
      change (portWordAt 𝐖 p).length + (portLens 𝐖 xs).sum = xs.length + 1
      rw [hp, ih hxs, Nat.add_comm]
  rw [runSrc, runSrc, bandCup_src Cat r.program 𝐖 ps _ (bandIds_empty Cat r.program), List.nil_append]
  by_cases hjk : j < k
  · have hlook : letterAtEntry 𝐖 cD extMap (pos, w, (q, oT, LetterPart.idents [n] 0 (some k))) (oT, j) =
        some (oD + j, 0) := by
      simp [letterAtEntry, identsLetter, hj, winOK, hjk, hbaseL]
    rw [letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap heL hlook,
      List.getElem?_append_left (by omega), wireIdent_src Cat r.program ps₁ hone₁ _ j (by omega)]
    rfl
  · have hlook : letterAtEntry 𝐖 cD extMap (pos', w', (q', oT, LetterPart.idents [n] k none)) (oT, j) =
        some (oD + leafCount 𝐈 + leafCount 𝐂 + (j - k), 0) := by
      simp [letterAtEntry, identsLetter, hj, winOK, Nat.le_of_not_gt hjk, hbaseR]
    rw [letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap heR hlook,
      List.getElem?_append_right (by omega), hl, hk,
      wireIdent_src Cat r.program ps₂ hone₂ _ _ (by omega)]
    rfl

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {lT lD : H} {cT f : CExpr P.R.signature} {yT yD : List (Fin d)} {p : ℕ × Bool}
  {vbT vbD iT : ℕ}

local notation "𝐍" => NodeSim T code act inProgram outP X 𝐖 passes 𝐌 U cT cD yT yD

/-- The split lookup supplies the source comparison when the disc omits the initial identity. -/
theorem NodeSim.wirePreWindows (hf : 𝐍 f 𝐋 (oT + 1) oD vbT vbD lT lD)
    (ht : PosAt cT (.comp (.identity p) f) oT iT vbT)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree f = true) (hfree' : OccFree 𝐋 = true)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (heL : (pos, w, (q, oT, LetterPart.idents [n] 0 (some k))) ∈ 𝐄)
    (heR : (pos', w', (q', oT, LetterPart.idents [n] k none)) ∈ 𝐄)
    (hbaseL : compressedBase cD (pos ++ q) 0 = oD)
    (hbaseR : compressedBase cD (pos' ++ q') 0 = oD + leafCount 𝐈 + leafCount 𝐂)
    (hone₁ : ∀ p ∈ ps₁, (portWordAt 𝐖 p).length = 1)
    (hone₂ : ∀ p ∈ ps₂, (portWordAt 𝐖 p).length = 1)
    (hk : k = ps₁.length) (hn : n = ps₁.length + ps₂.length) (hp : (portWordAt 𝐖 p).length = n) :
    𝐍 (.comp (.identity p) f) 𝐋 oT oD vbT vbD lT lD := by
  apply hf.wirePreIdent ht hact hfree hfree'
  intro j x hx _
  have hj : j < (portWordAt 𝐖 p).length := by
    simpa only [runSrc, lettersAt, List.length_map, List.length_range] using
      (List.getElem?_eq_some_iff.mp hx).1
  simp only [runSrc, lettersAt, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.some.injEq] at hx
  subst x
  exact letterMapD'_split hext hap heL heR hbaseL hbaseR hone₁ hone₂ hk hn (hp ▸ hj)


end SymPlGH.Paper.Section14Record
