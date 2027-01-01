module

public import SymPlGH.Paper.Section14PlusDiscRotSidesEntries
public import SymPlGH.Paper.Section14PlusWrapShift

/-!
# The letter map at the sides read off the entries (Section 14.10, Lemma 14.47)

The images of the letters of the sides commute with any map of the images (`rotSidesImg_map`), so reading the
symbolic targets of the entries (`rotSidesSym`) at the leaves of the disc gives the images at the letters of the disc
(`rotSidesImg_read`): where the letter map reads the entries of the sides and the seams at the disc standing at the
leaf `oD`, it agrees on every letter of the identities of the sources of the sides and of the layer of the sides with
the images `rotSidesImg` of the disc targets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The images commute with maps -/

section Map

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {α β : Type} (F : α → β)
  (pI : ℕ → ℕ → α) (sI sIR sIL : ℕ → α)

theorem sideTbImg_map (n t o : ℕ) (x : ℕ × ℕ) :
    F (sideTbImg n pI sI t o x) = sideTbImg n (fun t u => F (pI t u)) (fun m => F (sI m)) t o x := by
  unfold sideTbImg; split_ifs <;> rfl

theorem sideTfImg_map : ∀ (D : List (ℕ × Bool)) (t o : ℕ) (x : ℕ × ℕ),
    F (sideTfImg Cat ws pI sI D t o x) = sideTfImg Cat ws (fun t u => F (pI t u)) (fun m => F (sI m)) D t o x
  | [], _, _, _ => rfl
  | [a], t, o, x => sideTbImg_map F pI sI _ t o x
  | a :: b :: L, t, o, x => by
      unfold sideTfImg
      split_ifs
      · rfl
      · exact sideTfImg_map (b :: L) _ _ x
      · exact sideTbImg_map F pI sI _ _ _ x
      · rfl

theorem sideImgO_map (D : List (ℕ × Bool)) (o : ℕ) :
    ∀ (s : Option (ℕ × ℕ)) (x : ℕ × ℕ),
      F (sideImgO Cat ws pI sI D o s x) = sideImgO Cat ws (fun t u => F (pI t u)) (fun m => F (sI m)) D o s x
  | none, x => rfl
  | some _, x => by
      simp only [sideImgO, sideImgT]
      split_ifs <;> first | rfl | exact sideTfImg_map Cat ws F pI sI D _ _ x

theorem srcWO_map (s : Option (ℕ × ℕ)) : (srcWO sI s).map F = srcWO (fun m => F (sI m)) s := by
  cases s <;> rfl

/-- **The images of the letters of the sides commute with maps of the images.** -/
theorem rotSidesImg_map (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) (o oB : ℕ) (x : ℕ × ℕ) :
    F (rotSidesImg Cat ws pI sIR sIL D sR sL o oB x) =
      rotSidesImg Cat ws (fun t u => F (pI t u)) (fun m => F (sIR m)) (fun m => F (sIL m)) D sR sL o oB x := by
  unfold rotSidesImg
  split_ifs
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← srcWO_map F sIR, ← srcWO_map F sIL,
      ← List.map_append, List.getElem?_map]
    cases (srcWO sIR sR ++ srcWO sIL sL)[x.1 - o]? <;> rfl
  · unfold layerImg
    split_ifs
    · rfl
    · exact sideImgO_map Cat ws F pI sIL D _ sL x
    · exact sideImgO_map Cat ws F pI sIR D _ sR x
    · rfl

end Map

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

/-- **A target read at the disc `c` standing at the leaf `oD`**: the leaf of the part at its path, moved by the leaf of
the target, and the letter there. -/
def readTarget (c : CExpr P.R.signature) (oD : ℕ) (v : DiscTarget) : ℕ × ℕ :=
  (compressedBase c v.1 oD + v.2.1, v.2.2)

theorem letterAtEntry_partL (c : CExpr P.R.signature) (q : List Step) (oT p dl dp : ℕ) (x : ℕ × ℕ) :
    letterAtEntry (𝑊) c extMapOne (partL q oT (.ext rotOneTag [p, dl, dp])) x =
      if x = (oT, p) then some (compressedBase c q 0 + dl, dp) else none := by
  simpa [partL] using letterAtEntry_one (𝑊) c [] q [] oT p dl dp x

/-- **The letter map at the letters of a part read off its entries**: where the letter map reads the entries of a part
at the disc `c` at the leaf `oD`, it sends every letter of the part in `U` to its target read at the disc. -/
theorem sidePartEntries_read {c : CExpr P.R.signature} {oD : ℕ} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
    {s : CExpr P.R.signature} {o : ℕ} {tgt : ℕ × ℕ → DiscTarget}
    (hread : ∀ e ∈ sidePartEntries (𝑊) s o tgt, ∀ x y, letterAtEntry (𝑊) c extMapOne e x = some y → U x →
      lm x = (oD + y.1, y.2))
    {x : ℕ × ℕ} (hx : IsLetterOf (𝑊) s o x) (hu : U x) : lm x = readTarget c oD (tgt x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hm := sidePartEntries_mem (tgt := tgt) h1 h2 h3
  have := hread _ hm x _ (by rw [letterAtEntry_partL, if_pos rfl]) hu
  rw [this, readTarget, show oD = oD + 0 from rfl, compressedBase_add, Nat.add_zero]
  simp only [Nat.add_assoc]

/-- **The letter map at the sides read off the entries of the sides and the seams**: at every letter of the identities
of the sources of the sides and of the layer of the sides in `U`, the images of the targets read at the disc. -/
theorem rotSidesImg_read {c : CExpr P.R.signature} {oD : ℕ} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
    (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (cJ cR cL cLt cRt : List Item × List Item) (o : ℕ)
    (hread : ∀ e ∈ rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o, ∀ x y,
      letterAtEntry (𝑊) c extMapOne e x = some y → U x → lm x = (oD + y.1, y.2))
    (x : ℕ × ℕ)
    (hx : IsLetterOf (𝑊) (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) o x ∨
      IsLetterOf (𝑊) (layerE Cat ws (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL)) (rotSidesLeafB Cat ws oR oL cJ o) x)
    (hu : U x) :
    lm x = rotSidesImg Cat ws (fun t u => readTarget c oD (rotSidesPI oR oL ss (rotQp Cat ws cJ).length t u))
      (fun m => readTarget c oD (rotSideSIR oR oL ss (rotQp Cat ws cJ).length m))
      (fun m => readTarget c oD (rotSideSIL oR oL ss (rotQp Cat ws cJ).length m))
      (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL) o (rotSidesLeafB Cat ws oR oL cJ o) x := by
  rw [← rotSidesImg_map Cat ws (readTarget c oD)]
  rcases hx with hx | hx
  · exact sidePartEntries_read Cat ws (fun e he => hread e (List.mem_append_left _ he)) hx hu
  · exact sidePartEntries_read Cat ws (fun e he => hread e (List.mem_append_right _ he)) hx hu

end SymPlGH.Paper.Section14Composite
