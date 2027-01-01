module

public import SymPlGH.Paper.Section14PlusDiscRotSidesRead
public import SymPlGH.Paper.Section14PlusDiscRotSidesPlaced
public import SymPlGH.Paper.Section14RecordPlusValuePieces

/-!
# The sides of the expansion of the map of a rotated form given by their currents (Section 14.10, Lemma 14.47)

At a node of the map of a rotated form whose sides are read from its strings (`SideSpec`) and whose items left of the
string in the source and right of it in the target are those of its sides (no item at an identity, one wire at a map
`β`), the identities of the sources of the sides of the expansion and its layer of the sides are `sidesSrcE` and
`layerE` at the currents of the sides (`sideCurs`): a side that is a map is the transport past the dual ports with its
current legs bent (`sideE_eq_sideEO`, `rotNode_layer_eq`). The seams found for the sides (`seamsOf`) are maps where the
sides are (`seamsShaped_of_seamsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

/-- **The items of a side**: none left of the string and right of it for an identity, one wire each for a map. -/
def RotSideWires (o : Option (RotSide P)) (cS cT : List Item) : Prop :=
  (o = none → cS = [] ∧ cT = []) ∧ ∀ sp, o = some sp → ∃ a b, cS = [.wire a] ∧ cT = [.wire b]

variable {ws leg}

theorem sideSpec_some_wires {K : RecordKit} {i ji ja : ℕ} {Yf : Word} {cS cT : List Item} {sp : RotSide P}
    (hspec : SideSpec Cat ws leg K i ji ja Yf (itemsWord ws cS) (itemsWord ws cT) (some sp))
    (hw : ∃ a b, cS = [.wire a] ∧ cT = [.wire b]) :
    ∃ a b N, cS = [.wire a] ∧ cT = [.wire b] ∧ Cat.wl a = [(N, true)] ∧
      Cat.bank (Cat.trW (WordNode.dualWord Yf) N) ∧ Cat.trW Yf (Cat.trW (WordNode.dualWord Yf) N) = N ∧
      Cat.wl b = [(Cat.trW (WordNode.dualWord Yf) N, true)] ∧ (Cat.inclusion (Cat.side a) a).isSome ∧
      sideCurs (some sp) = some (N, Cat.trW (WordNode.dualWord Yf) N) := by
  obtain ⟨a, b, rfl, rfl⟩ := hw
  obtain ⟨a', b', N, x₀, y₀, hS, hT, -, -, hwa, hbk, hrt, hwb, hx, -, rfl⟩ := hspec
  simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, List.cons.injEq,
    and_true] at hS hT
  subst hS hT
  have hinc : (Cat.inclusion (Cat.side a) a).isSome := by
    unfold PlusCatalogue.occAt at hx
    cases h : Cat.inclusion (Cat.side a) a with
    | none => rw [h] at hx; cases hx
    | some _ => rfl
  refine ⟨a, b, N, rfl, rfl, hwa, hbk, hrt, hwb, hinc, ?_⟩
  simp [sideCurs, hwa, hwb]

/-- **A side of the expansion is the side given by its currents.** -/
theorem sideE_eq_sideEO (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {K : RecordKit} {i ji ja : ℕ} {c₁ cS cT : List Item} {o : Option (RotSide P)} (x : CExpr P.R.signature)
    (hspec : SideSpec Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cS)
      (itemsWord ws cT) o)
    (hw : RotSideWires o cS cT) :
    Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cS cT x = sideEO Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs o) ∧
      Cat.ports ws cS = srcPortsO Cat ws (sideCurs o) ∧ Cat.ports ws cT = tgtPortsO Cat ws (sideCurs o) := by
  cases o with
  | none =>
      obtain ⟨rfl, rfl⟩ := hw.1 rfl
      exact ⟨rfl, rfl, rfl⟩
  | some sp =>
      obtain ⟨a, b, N, rfl, rfl, hwa, hbk, hrt, hwb, hinc, hc⟩ := sideSpec_some_wires Cat hspec (hw.2 sp rfl)
      set D := dualPorts (Cat.ports ws c₁) with hD
      have hpw : Cat.portsWord ws D = WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) := by
        rw [show Cat.portsWord ws D = Cat.pws ws D from rfl, hD, pws_dualPorts]
      have hcond : (Cat.inclusion (Cat.side a) a).isSome ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
          Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
          Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] := by
        rw [hpw]
        refine ⟨hinc, hbk, ?_, hwb⟩
        rw [htr, hD, pws_dualPorts]
        exact hrt
      rw [hc]
      refine ⟨?_, ?_, ?_⟩
      · simp only [PlusCatalogue.sideE, if_true, PlusCatalogue.sideCore, hwa, if_pos hcond]
        rw [hpw]
        rfl
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hwa, srcPortsO]
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hwb, tgtPortsO]

/-- **The identities of the sources of the sides and the layer of the sides of the expansion** at a node of the map of a
rotated form are those given by the currents of its sides. -/
theorem rotNode_layer_eq (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    {K : RecordKit} {i : ℕ} {c₁ cR cL cLt cRt : List Item} {oR oL : Option (RotSide P)} (xR xL : CExpr P.R.signature)
    (hR : SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cR)
      (itemsWord ws cRt) oR)
    (hL : SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cL)
      (itemsWord ws cLt) oL)
    (hwR : RotSideWires oR cR cRt) (hwL : RotSideWires oL cL cLt) :
    Cat.idPorts ws (Cat.ports ws (cR ++ cL)) = sidesSrcE Cat ws (sideCurs oR) (sideCurs oL) ∧
      CExpr.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR)) (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cL cLt xL))
        (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cR cRt xR) (Cat.idPorts ws (Cat.ports ws cLt))) =
      layerE Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs oR) (sideCurs oL) := by
  obtain ⟨eR, pR, -⟩ := sideE_eq_sideEO Cat htr xR hR hwR
  obtain ⟨eL, pL, tL⟩ := sideE_eq_sideEO Cat htr xL hL hwL
  refine ⟨?_, ?_⟩
  · rw [sidesSrcE, show Cat.ports ws (cR ++ cL) = Cat.ports ws cR ++ Cat.ports ws cL by
      simp [PlusCatalogue.ports, List.flatMap_append], pR, pL]
  · rw [eR, eL, pR, tL]; rfl

/-! ## The seams -/

variable (cands : Bool → List Letter)

theorem seamsOf_shape {i : ℕ} {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m k : ℕ) (l : List (Option (RotSide P) × Option (RotSide P))),
      seamsOf Cat ws leg cands i oR oL D m k = some l →
      l.length = k ∧ ∀ e ∈ l, (oR.isSome → e.1.isSome) ∧ (oL.isSome → e.2.isSome)
  | m, 0, l, h => by
      simp only [seamsOf, Option.some.injEq] at h
      subst h; simp
  | m, k + 1, l, h => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨sR, hR, sL, hL, l', hl', rfl⟩ := h
      obtain ⟨hlen, hmem⟩ := seamsOf_shape (m + 1) k l' hl'
      refine ⟨by simp [hlen], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp h
          simp only [seamSide, Option.map_eq_some_iff] at hR
          obtain ⟨sm, -, rfl⟩ := hR
          rfl
        · obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp h
          simp only [seamSide, Option.map_eq_some_iff] at hL
          obtain ⟨sm, -, rfl⟩ := hL
          rfl
      · exact hmem e he

/-- **The seams found for the sides are maps where the sides are.** -/
theorem seamsShaped_of_seamsOf {i : ℕ} {oR oL : Option (RotSide P)} {c₁ : List Item}
    {ss : List (Option (RotSide P) × Option (RotSide P))}
    (h : seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws c₁) 1 ((rotPorts Cat ws c₁).length - 1) = some ss)
    (hn : dualPorts (Cat.ports ws c₁) ≠ []) :
    SeamsShaped oR oL ss (dualPorts (Cat.ports ws c₁)).length := by
  obtain ⟨hlen, hmem⟩ := seamsOf_shape Cat cands 1 _ ss h
  rw [rotPorts_eq_of_ne Cat ws hn] at hlen
  intro m hm
  have hm' : m < ss.length := by omega
  have he : ss.getD m (none, none) ∈ ss := by
    rw [List.getD_eq_getElem _ _ hm']; exact List.getElem_mem hm'
  exact hmem _ he

end SymPlGH.Paper.Section14Composite
