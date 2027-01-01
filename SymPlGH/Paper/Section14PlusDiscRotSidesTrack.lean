module

public import SymPlGH.Paper.Section14PlusDiscRotSidesRead
public import SymPlGH.Paper.Section14PlusDiscRotSidesPlaced
public import SymPlGH.Paper.Section14PlusDiscFamilyInnerDef

/-!
# The entries of the sides after the insertions of cups (Section 14.10, Lemma 14.47)

Along a history of insertions of cups (`DiscInsE`), an entry reading a map of the kinds of the disc is carried to an
entry reading the same map of the kinds at a moved path, the move depending on the path only (`DiscInsE.track_atoms`).
So where the letter map reads the entries after the history at the actual disc, it agrees on the letters of the sides
with the images of the targets moved along the history and read at the actual disc (`rotSidesImg_readActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Track

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
  {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- **The entries reading maps of the kinds are carried along a history of insertions**, to the same maps at paths
moved by a map of paths. -/
theorem DiscInsE.track_atoms {d : Disc W A} {E : List (List Step × List W × (List Step × ℕ × π))} :
    ∀ {G : Disc W A} {EG : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ},
      DiscInsE K isDisc splitAt cutAt d E G EG σ →
      ∃ f : List Step → List Step, ∀ (P : List Step) (a : A), (d.term K).sub P = some (.atom a) →
        (G.term K).sub (f P) = some (.atom a) ∧
        ∀ e ∈ E, e.1 ++ e.2.2.1 = P → isDisc e.2.2.2.2 = false →
          ∃ e' ∈ EG, e'.1 ++ e'.2.2.1 = f P ∧ e'.2.2.2 = e.2.2.2
  | _, _, _, .refl _ _ => ⟨id, fun P a h => ⟨h, fun e he hP _ => ⟨e, he, hP, rfl⟩⟩⟩
  | _, _, _, .cup (F := F) (E' := E') n X k hprev _ _ _ => by
      obtain ⟨f, hf⟩ := DiscInsE.track_atoms hprev
      refine ⟨fun P => Disc.insT K F n X (f P), fun P a h => ?_⟩
      obtain ⟨hsub, hent⟩ := hf P a h
      refine ⟨Disc.insT_atom F n X (f P) a hsub, fun e he hP hd => ?_⟩
      obtain ⟨e', he', hP', hk⟩ := hent e he hP hd
      have hnone : Disc.insId K F n X (f P) = none := by
        cases hi : Disc.insId K F n X (f P) with
        | none => rfl
        | some s =>
            obtain ⟨w, hw⟩ := Disc.insId_sub F n X (f P) s hi
            rw [hsub] at hw; cases hw
      have hd' : isDisc e'.2.2.2.2 = false := by rw [hk]; exact hd
      refine ⟨(Disc.insT K F n X (e'.1 ++ e'.2.2.1), e'.2.1, ([], e'.2.2.2)), ?_, by simp [hP'], by rw [hk]⟩
      simp only [insEL, List.mem_cons, List.mem_flatMap]
      refine Or.inr ⟨e', he', ?_⟩
      simp only [insEnt, hd', Bool.false_eq_true, if_false, hP', hnone]
      exact List.mem_singleton_self _

end Track

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

/-- A target moved by a map of paths. -/
def moveTarget (f : List Step → List Step) (v : DiscTarget) : DiscTarget := (f v.1, v.2)

variable {ws} in
/-- **The letter map at the sides after the insertions of cups**: where the letter map reads the entries after a
history of insertions from the disc with the seams (containing the entries of the sides and the seams) at the actual
disc `G` standing at `oD`, it agrees on the letters of the sides with the images of the targets moved along the history
and read at `G`. -/
theorem rotSidesImg_readActual {splitAt : ℕ → LetterPart → Option (LetterPart × LetterPart)}
    {cutAt : ℕ → ℕ → LetterPart → Option (LetterPart × LetterPart)}
    (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) (c₂ : List Item)
    (dJ : Disc Letter (Piece P)) (cJ cR cL cLt cRt : List Item × List Item) (o : ℕ)
    (hn : dualPorts (Cat.ports ws cJ.1) ≠ [])
    (hss : SeamsShaped oR oL ss (dualPorts (Cat.ports ws cJ.1)).length)
    {E0 EG : List LetterEntry} {G : Disc Letter (Piece P)} {σ : ℕ → ℕ}
    (hist : DiscInsE 𝐊 isDiscL splitAt cutAt (rotDisc' Cat ws oR oL ss cJ.1 c₂ dJ) E0 G EG σ)
    (hE0 : ∀ e ∈ rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o, e ∈ E0)
    {oD : ℕ} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
    (hread : ∀ e ∈ EG, ∀ x y, letterAtEntry (𝑊) (𝐅 G) extMapOne e x = some y → U x → lm x = (oD + y.1, y.2)) :
    ∃ f : List Step → List Step,
      (∀ (Q : List Step) (a : Piece P), ((rotDisc' Cat ws oR oL ss cJ.1 c₂ dJ).term 𝐊).sub Q = some (.atom a) →
        (G.term 𝐊).sub (f Q) = some (.atom a)) ∧
      ∀ x : ℕ × ℕ, (IsLetterOf (𝑊) (sidesSrcE Cat ws (sideCurs oR) (sideCurs oL)) o x ∨
        IsLetterOf (𝑊) (layerE Cat ws (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL)) (rotSidesLeafB Cat ws oR oL cJ o) x) →
        U x →
        lm x = rotSidesImg Cat ws
          (fun t u => readTarget (𝐅 G) oD (moveTarget f (rotSidesPI oR oL ss (rotQp Cat ws cJ).length t u)))
          (fun m => readTarget (𝐅 G) oD (moveTarget f (rotSideSIR oR oL ss (rotQp Cat ws cJ).length m)))
          (fun m => readTarget (𝐅 G) oD (moveTarget f (rotSideSIL oR oL ss (rotQp Cat ws cJ).length m)))
          (rotQp Cat ws cJ) (sideCurs oR) (sideCurs oL) o (rotSidesLeafB Cat ws oR oL cJ o) x := by
  obtain ⟨f, hf⟩ := DiscInsE.track_atoms hist
  refine ⟨f, fun Q a h => (hf Q a h).1, fun x hx hu => ?_⟩
  rw [← rotSidesImg_map Cat ws (fun v => readTarget (𝐅 G) oD (moveTarget f v))]
  -- the entry of the letter and its target, placed in the disc
  set sym := rotSidesSym Cat ws oR oL ss cJ o with hsym
  have hmem : partL (sym x).1 x.1 (.ext rotOneTag [x.2, (sym x).2.1, (sym x).2.2]) ∈
      rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o := by
    rcases hx with hx | hx
    · exact List.mem_append_left _ (sidePartEntries_mem hx.1 hx.2.1 hx.2.2)
    · exact List.mem_append_right _ (sidePartEntries_mem hx.1 hx.2.1 hx.2.2)
  have hat : AtomAt Cat ws (rotDisc' Cat ws oR oL ss cJ.1 c₂ dJ) (sym x) := by
    have hq : rotQp Cat ws cJ = dualPorts (Cat.ports ws cJ.1) := rfl
    simp only [hsym, rotSidesSym, hq]
    rcases rotSidesImg_val Cat ws (pI := rotSidesPI oR oL ss (dualPorts (Cat.ports ws cJ.1)).length)
        (sIR := rotSideSIR oR oL ss (dualPorts (Cat.ports ws cJ.1)).length)
        (sIL := rotSideSIL oR oL ss (dualPorts (Cat.ports ws cJ.1)).length)
        (dualPorts (Cat.ports ws cJ.1)) (sideCurs oR) (sideCurs oL) o (rotSidesLeafB Cat ws oR oL cJ o) x with
      ⟨t, u, h⟩ | ⟨m, h⟩ | ⟨m, h⟩
    · rw [h]; exact atomAt_PI Cat ws oR oL ss cJ.1 c₂ dJ hn t u
    · rw [h]; exact atomAt_SIR Cat ws oR oL ss cJ.1 c₂ dJ hn hss m
    · rw [h]; exact atomAt_SIL Cat ws oR oL ss cJ.1 c₂ dJ hn hss m
  obtain ⟨a, ha⟩ := hat
  obtain ⟨-, hent⟩ := hf (sym x).1 a ha
  obtain ⟨e', he', hP', hk⟩ := hent _ (hE0 _ hmem) (by simp [partL]) rfl
  have hl : letterAtEntry (𝑊) (𝐅 G) extMapOne e' x = some (compressedBase (𝐅 G) (f (sym x).1) 0 + (sym x).2.1,
      (sym x).2.2) := by
    simp [letterAtEntry, hk, hP', partL, extMapOne, rotOneTag]
  rw [hread e' he' x _ hl hu]
  have hb : ∀ p, compressedBase (𝐅 G) p oD = oD + compressedBase (𝐅 G) p 0 := fun p => by
    simpa using compressedBase_add (𝐅 G) p oD 0
  simp only [readTarget, moveTarget, hsym, rotSidesSym, hb, Nat.add_assoc]

end SymPlGH.Paper.Section14Composite
