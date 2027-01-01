module

public import SymPlGH.Paper.Section14PlusDiscRotTopLabels
public import SymPlGH.Paper.Section14PlusDiscKeySlice
public import SymPlGH.Paper.Section14PlusDiscReaderInv

/-! # The rotated-prefix labels at a seat from the key parts of the node -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {oR oL : Option (Section14Composite.RotSide P)}
  {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
  {c₁ c₂ : List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {i tR tL j k : ℕ} {RT : RecordDatum P.L} {d : ℕ} {code : RT.Perms ↪ Fin d}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program 𝐥 K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐅" Δ:arg => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r 𝐊𝐒
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode
local notation "𝐝" => rotDisc' Cat r.program oR oL ss c₁ c₂ dJ
local notation "𝐌" => 𝐅 (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ)

theorem Record.keyPartsAt_rotMap (Cat : PlusCatalogue P) (K : RecordKit) (cands : Bool → List Letter)
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hj : j < i) :
    𝐤𝐩 i = KeyParts.ofDisc (𝐊𝐒 i tR tL j k (𝐤𝐩 j).disc) := by
  rw [Record.keyPartsAt_eq he]
  simp only [nodeDiscKeys, ite_eq_left hj]

theorem rotTopLabels_at_keys
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hj : j < i)
    (hJ : (Record.partsAt' Cat 𝐥 cands K r j).disc = some dJ)
    (hΔ : (Record.partsAt' Cat 𝐥 cands K r i).disc = some 𝐝)
    {N : ℕ} (cz : Fin N → Fin d) (hN : 𝐤𝐃.length ≤ N)
    (hone : ∀ (v : Fin N) (i' j' : ℕ), 𝐤𝐃[v.val]? = some (.rot i' j' none) → cz v = code 1)
    (w : ℕ) (hks : KeysAt 𝐤𝐃 w (𝐤𝐩 i).disc) :
    RotTopLabels code 𝐌.varKinds (List.ofFn cz) w (nVars 𝐌 - nVars (𝐅 dJ)) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have heD : r.exprs.getD i (.cup 0) = .rotMap tR tL j k := by simp [List.getD, he]
  have hrot := rotDiscKeysS_ok' Cat K r cands
  have hJJ : Keyed Cat K r 𝐥 (𝐅 dJ) (𝐤𝐩 j).disc :=
    (keyed_iff_forall₂ Cat K r 𝐥 _ _).mpr ((Record.partsKeyed_keyPartsAt hrot j).1 dJ hJ)
  have hmap : rotMapDisc' Cat r.program 𝐥 cands K (r.exprLegs K) (some dJ) i tR tL j k = some 𝐝 := by
    rw [partsAt'_eq_env Cat 𝐥 cands K r i hi, he', nodePartsWith_rotMap] at hΔ
    simp only [Record.envParts', ite_eq_left hj, hJ] at hΔ
    split at hΔ
    · rename_i d' hd'
      simp only [discParts, Option.some.injEq] at hΔ
      rw [hd', hΔ]
    · cases hΔ
  have hE := hrot i tR tL j k dJ 𝐝 (𝐤𝐩 j).disc heD hJJ hmap
  rw [Record.keyPartsAt_rotMap Cat K cands he hj] at hks
  exact rotTopLabels_mid Cat K r hJJ hE
    (rotTopLabels_nodeKeys Cat K r cands heD hJJ hmap 𝐤𝐃 cz hN w hks hone)


end SymPlGH.Paper.Section14Record
