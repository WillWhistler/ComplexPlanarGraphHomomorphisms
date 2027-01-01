module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenamePlus
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# The expansion of the old nodes over an extended program

When nodes are appended to the program of a record, the expansion of an old node of the expressions over the new
program is its old expansion with the ports renamed by `PlusCatalogue.plusRen` (`nodePlus_extend`, `plusFrom_extend`):
every piece of the expansion (identities, cups, caps, crossings, the legs of the local tensors, the listed readouts
with their absorbed crossings, the trees of the detached trees) reads its ports through addresses that the renaming
carries to the new ones. The pieces at the legs must be renamed in the same way (`PlusCatalogue.LegRen`), as the
markers are (`legTag_legRen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) {ws ws' : WordProgram}

local notation "σ" => Cat.plusRen ws ws'

/-! ## Ports and the pieces built on them -/

section Pieces

variable (h : Cat.FlatExt ws ws')
include h

theorem colourPort_ren (s c : Bool) : Cat.colourPort ws' s c = renamePort σ (Cat.colourPort ws s c) := by
  simp only [colourPort, renamePort, plusRen_leafAddr _ h _ (Cat.colourLetter_mem s c)]

theorem crossP_ren (s c : Bool) (p : ℕ × Bool) (hp : p.1 < Cat.n1 ws) :
    Cat.crossProgram ws' s c (renamePort σ p) = renameP σ (Cat.crossProgram ws s c p) := by
  simp only [crossProgram, renameP, renamePort, plusRen_catAddr _ _ hp, plusRen_low _ _ hp]

theorem idPorts_ren : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, p.1 < Cat.n1 ws) →
    Cat.idPorts ws' (ps.map (renamePort σ)) = renameP σ (Cat.idPorts ws ps)
  | [], _ => by simp [idPorts, renameP, renamePort, plusRen_emptyAddr _ h]
  | [p], _ => rfl
  | p :: q :: ps, hp => by
      have ih := idPorts_ren (q :: ps) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons] at ih ⊢
      simp only [idPorts, renameP, ih]

theorem dualPorts_ren (ps : List (ℕ × Bool)) :
    dualPorts (ps.map (renamePort σ)) = (dualPorts ps).map (renamePort σ) := by
  simp [dualPorts, renamePort]

theorem cupPorts_ren : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, p.1 < Cat.n1 ws) →
    Cat.cupPorts ws' (ps.map (renamePort σ)) = renameP σ (Cat.cupPorts ws ps)
  | [], _ => by simp [cupPorts, renameP, renamePort, plusRen_emptyAddr _ h]
  | [p], _ => rfl
  | p :: q :: ps, hp => by
      have ih := cupPorts_ren (q :: ps) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons] at ih ⊢
      simp only [cupPorts, renameP]
      rw [ih]
      rfl

theorem capPorts_ren : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, p.1 < Cat.n1 ws) →
    Cat.capPorts ws' (ps.map (renamePort σ)) = renameP σ (Cat.capPorts ws ps)
  | [], _ => by simp [capPorts, renameP, renamePort, plusRen_emptyAddr _ h]
  | [p], _ => rfl
  | p :: q :: ps, hp => by
      have hq : ∀ x ∈ q :: ps, x.1 < Cat.n1 ws := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      have ih := capPorts_ren (q :: ps) hq
      have hd : ∀ x ∈ dualPorts (q :: ps), x.1 < Cat.n1 ws := by
        intro x hx
        simp only [dualPorts, List.mem_map, List.mem_reverse] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hq y hy
      have e1 := idPorts_ren Cat h (dualPorts (q :: ps)) hd
      have e2 := idPorts_ren Cat h (q :: ps) hq
      rw [← dualPorts_ren Cat h] at e1
      simp only [List.map_cons] at ih e1 e2 ⊢
      simp only [capPorts, renameP, ih, e1, e2]

theorem crossPinv_ren (s c : Bool) (p : ℕ × Bool) (hp : p.1 < Cat.n1 ws) :
    Cat.crossPinv ws' s c (renamePort σ p) = renameP σ (Cat.crossPinv ws s c p) := by
  have e := crossP_ren Cat h s c (p.1, !p.2) hp
  simp only [renamePort] at e
  simp only [crossPinv, renameP, colourPort_ren Cat h, renamePort, e]

theorem crossLeftRev_ren (s c : Bool) : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, p.1 < Cat.n1 ws) →
    Cat.crossLeftRev ws' s c (ps.map (renamePort σ)) = renameP σ (Cat.crossLeftRev ws s c ps)
  | [], _ => by simp [crossLeftRev, renameP, colourPort_ren Cat h]
  | q :: rest, hp => by
      have hr : ∀ x ∈ rest, x.1 < Cat.n1 ws := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      have ih := crossLeftRev_ren s c rest hr
      have e1 := idPorts_ren Cat h rest.reverse (fun x hx => hr x (List.mem_reverse.mp hx))
      rw [List.map_reverse] at e1
      simp only [List.map_cons, crossLeftRev, crossLeft1, renameP, ih, e1,
        crossP_ren Cat h s c q (hp q (List.mem_cons_self ..))]

theorem crossLeft_ren (s c : Bool) (ps : List (ℕ × Bool)) (hp : ∀ p ∈ ps, p.1 < Cat.n1 ws) :
    Cat.crossLeft ws' s c (ps.map (renamePort σ)) = renameP σ (Cat.crossLeft ws s c ps) := by
  unfold crossLeft
  rw [← List.map_reverse, crossLeftRev_ren Cat h s c _ (fun x hx => hp x (List.mem_reverse.mp hx))]

theorem crossRight_ren (s c : Bool) : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, p.1 < Cat.n1 ws) →
    Cat.crossRight ws' s c (ps.map (renamePort σ)) = renameP σ (Cat.crossRight ws s c ps)
  | [], _ => by simp [crossRight, renameP, colourPort_ren Cat h]
  | p :: ps, hp => by
      have hr : ∀ x ∈ ps, x.1 < Cat.n1 ws := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, crossRight, crossRight1, renameP, crossRight_ren s c ps hr,
        idPorts_ren Cat h ps hr, crossPinv_ren Cat h s c p (hp p (List.mem_cons_self ..))]

end Pieces

/-! ## The legs of the local tensors -/

/-- **The pieces at the legs are renamed** with the ports. -/
def LegRen (ws ws' : WordProgram) (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) : Prop :=
  ∀ i j o a, a ∈ Cat.letters → leg' i j o a = renameP (Cat.plusRen ws ws') (leg i j o a)

theorem legTag_legRen (h : Cat.FlatExt ws ws') : Cat.LegRen ws ws' (Cat.legTag ws) (Cat.legTag ws') := by
  intro i j o a ha
  simp only [legTag, renameP, renamePort, plusRen_leafAddr _ h _ ha]

variable {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem readsAt_ren (h : Cat.FlatExt ws ws') (lg lg' : ℕ → Letter → CExpr P.R.signature)
    (hl : ∀ o a, a ∈ Cat.letters → lg' o a = renameP σ (lg o a)) :
    ∀ (off : ℕ) (u : Word), (∀ a ∈ u, a ∈ Cat.letters) →
      Cat.readsAt ws' lg' off u = renameP σ (Cat.readsAt ws lg off u)
  | _, [], _ => by simp [readsAt, renameP, renamePort, plusRen_emptyAddr _ h]
  | off, a :: rest, hu => by
      simp only [readsAt, renameP, hl off a (hu a (List.mem_cons_self ..)),
        readsAt_ren h lg lg' hl (off + 1) rest (fun b hb => hu b (List.mem_cons_of_mem _ hb))]

theorem occAt_ren (h : Cat.FlatExt ws ws') (hL : Cat.LegRen ws ws' leg leg') (i j : ℕ)
    (k : Option (Fin P.R.signature.coupons)) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) :
    Cat.occAt ws' leg' i j k u v = (Cat.occAt ws leg i j k u v).map (renameP σ) := by
  cases k with
  | none => rfl
  | some k =>
      simp only [occAt, Option.map_some, wrapOcc, renameP]
      rw [readsAt_ren Cat h (leg i j) (leg' i j) (fun o a ha => hL i j o a ha) 0 u hu,
        readsAt_ren Cat h (leg i j) (leg' i j) (fun o a ha => hL i j o a ha) u.length v hv]

theorem flatW_letters (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  simp only [flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact Cat.wl_listed b a hb

theorem wl_letters (b : Letter) : ∀ a ∈ Cat.wl b, a ∈ Cat.letters := fun a ha => Cat.wl_listed b a ha

theorem colour_letters (s c : Bool) : ∀ a ∈ [Cat.colourLetter s c], a ∈ Cat.letters := by
  intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact Cat.colourLetter_mem s c

end PlusCatalogue

end SymPlGH.Paper.Section14Record
