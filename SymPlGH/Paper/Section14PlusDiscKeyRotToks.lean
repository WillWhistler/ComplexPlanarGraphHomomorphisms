module

public import SymPlGH.Paper.Section14PlusDiscKeyToks
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapToks

/-!
# The tokens of the keys of the map of a rotated form in the disc with the seams (Lemma 14.36)

At a map of a rotated form the legs of the discs carry a reader exactly at the sources `o = 0` of the local tensors `0`
and `1` (the inclusions of the sides), and the source of an inclusion is one wire. So the keys of the inclusion of a
side are its reader (keyed by the reader after the transport past the first port where there is a port) and its local
tensor, those of the adjoint of an inclusion its local tensor (`rotInclToks`). The keys of the map of a rotated form in
the disc with the seams are then fixed tokens read off the data of the disc (`rotMapData`: whether each side is present,
the number of ports and of the ports of the wraps), followed by the keys of the disc of the map of the form
(`rotLitToks`, `rotDiscKeysS_toks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Paper.Section14Composite SymPlGH.NativeOwner

/-! ## The fixed tokens -/

/-- The tokens of the keys of the inclusion of the side `s` at the counter `j`, with `nports` ports. -/
def rotInclToks (i : ℕ) (s : Bool) (j nports : ℕ) : List CToken :=
  [keyTok (if 0 < nports then .trans i s 0 else .rot i j (some (0, 0))), keyTok (.rot i j none)]

/-- **The fixed tokens of the keys of the map of a rotated form** at the node `i` in the disc with the seams, with the
counters `jA`, `jI` at the seams: the inclusions of the right and of the left side, the seams in their order, the
adjoints of the inclusions of the left and of the right side. -/
def rotLitToks (jA jI : Bool → ℕ → ℕ) (i nports n : ℕ) (hasR hasL : Bool) : List CToken :=
  (if hasR then rotInclToks i true 0 nports else []) ++ (if hasL then rotInclToks i false 1 nports else []) ++
    ((seamOrder n hasR hasL).flatMap fun sm => (seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)).map keyTok) ++
    (if hasL then [keyTok (.rot i 2 none)] else []) ++ (if hasR then [keyTok (.rot i 3 none)] else [])

/-! ## The keys of the sides -/

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

/-- The legs of the local tensors of a map of a rotated form at the node `i`: one variable at the sources of the
inclusions, none elsewhere. -/
def RotLegsAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) : Prop :=
  ∀ j o a, plusVarCount (leg i j o a) = if j < 2 ∧ o = 0 then 1 else 0

theorem rotLegKeysAt_nil_of {i j : ℕ} (h : ∀ o a, plusVarCount (leg i j o a) = 0) :
    ∀ (offset : ℕ) (w : Word), rotLegKeysAt leg i j offset w = []
  | _, [] => rfl
  | offset, a :: rest => by rw [rotLegKeysAt, h, rotLegKeysAt_nil_of h (offset + 1) rest]; rfl

theorem rotLegKeysAt_pos {i j : ℕ} (hl : RotLegsAt leg i) :
    ∀ (offset : ℕ), 1 ≤ offset → ∀ (w : Word), rotLegKeysAt leg i j offset w = []
  | _, _, [] => rfl
  | offset, ho, a :: rest => by
      rw [rotLegKeysAt, hl, if_neg (by omega), rotLegKeysAt_pos hl (offset + 1) (by omega) rest]; rfl

theorem rotSidePieces_src {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {sp : RotSide P}
    (h : rotSidePieces Cat ws leg K i ji ja Yf uS uT = some (some sp)) : ∃ x, sp.incl.src = [x] := by
  unfold rotSidePieces at h
  split at h
  · simp at h
  · rename_i a b
    split at h
    · rename_i N hN
      split_ifs at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, -, y, -, rfl⟩ := h
      exact ⟨_, hN⟩
    · simp at h
  · simp at h

theorem rotSideInclKeys_toks {i : ℕ} (hl : RotLegsAt leg i) {j : ℕ} (hj : j < 2) (s : Bool) (n : ℕ) {sp : RotSide P} {x : Letter}
    (hx : sp.incl.src = [x]) : (rotSideInclKeys leg i j s n (some sp)).map keyTok = rotInclToks i s j n := by
  have h0 : plusVarCount (leg i j 0 x) = 1 := by rw [hl]; simp [hj]
  simp only [rotSideInclKeys, rotOccKeys, hx, List.length_singleton, rotLegKeysAt_pos hl 1 le_rfl, rotLegKeysAt, h0,
    List.append_nil]
  simp [rotInclKey, rotInclToks, hj]

theorem rotSideAdjKeys_toks {i : ℕ} (hl : RotLegsAt leg i) {j : ℕ} (hj : 2 ≤ j) (sp : RotSide P) :
    (rotSideAdjKeys leg i j (some sp)).map keyTok = [keyTok (.rot i j none)] := by
  have h0 : ∀ o a, plusVarCount (leg i j o a) = 0 := fun o a => by rw [hl, if_neg (by omega)]
  simp [rotSideAdjKeys, rotOccKeys, rotLegKeysAt_nil_of h0]

/-- **The keys of the map of a rotated form in the disc with the seams, as tokens**: the fixed tokens of its data, then
the keys of the disc of the map of the form; none where the data is missing. -/
theorem rotDiscKeysS_toks (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (jA jI : Bool → ℕ → ℕ)
    {i : ℕ} (hl : RotLegsAt leg i) (tR tL j k : ℕ) (dk : List PlusVarKey) :
    (rotDiscKeysS Cat ws leg K legs jA jI i tR tL j k dk).map keyTok =
      match rotMapData Cat ws leg K legs tR tL j k i with
      | some d => rotLitToks jA jI i (Cat.ports ws d.2.2.1).length (rotPorts Cat ws d.2.2.1).length d.1.isSome
          d.2.1.isSome ++ dk.map keyTok
      | none => [] := by
  unfold rotDiscKeysS rotMapData
  rcases legs tR with _ | lR
  · rfl
  rcases legs tL with _ | lL
  · rfl
  rcases legs j with _ | lJ
  · rfl
  simp only []
  rcases splitItems ws k lJ.2 with _ | cJ <;>
    rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;>
    try rfl
  simp only []
  split_ifs
  · rcases hR : rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
        (itemsWord ws cR.1) (itemsWord ws cRt.2) with _ | oR <;>
      rcases hL : rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
        (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL <;> try rfl
    simp only [List.map_append, rotLitToks, Option.isSome_map, List.map_flatMap]
    have hn1 : ∀ j s n, rotSideInclKeys leg i j s n (none : Option (RotSide P)) = [] := fun _ _ _ => rfl
    have hn2 : ∀ j, rotSideAdjKeys leg i j (none : Option (RotSide P)) = [] := fun _ => rfl
    rcases oR with _ | spR <;> rcases oL with _ | spL
    · simp [rotSideInclKeys, rotSideAdjKeys]
    · obtain ⟨x, hx⟩ := rotSidePieces_src hL
      simp [rotSideInclKeys_toks hl (by omega : 1 < 2) false _ hx, rotSideAdjKeys_toks hl (le_refl 2), hn1, hn2]
    · obtain ⟨x, hx⟩ := rotSidePieces_src hR
      simp [rotSideInclKeys_toks hl (by omega : 0 < 2) true _ hx, rotSideAdjKeys_toks hl (by omega : 2 ≤ 3), hn1, hn2]
    · obtain ⟨x, hx⟩ := rotSidePieces_src hR
      obtain ⟨y, hy⟩ := rotSidePieces_src hL
      simp [rotSideInclKeys_toks hl (by omega : 0 < 2) true _ hx, rotSideInclKeys_toks hl (by omega : 1 < 2) false _ hy,
        rotSideAdjKeys_toks hl (le_refl 2), rotSideAdjKeys_toks hl (by omega : 2 ≤ 3)]
  · rfl

end SymPlGH.Paper.Section14Record
