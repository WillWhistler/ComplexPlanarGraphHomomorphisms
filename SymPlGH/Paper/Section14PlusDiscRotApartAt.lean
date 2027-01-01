module

public import SymPlGH.Paper.Section14PlusDiscC1Apart
public import SymPlGH.Paper.Section14PlusDiscRotApartAll
public import SymPlGH.Paper.Section14PlusDiscRotSidesEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyVarSpecs

/-!
# The letter entries of the maps of rotated forms are apart, at the sides read off the strings (Section 14.10, Lemma 14.47)

At a node of the map of a rotated form, the entries of its sides and seams need to be apart only at the sides and the
seams that the construction reads (`rotMap_extApart_at`). The entries `rotSidesEntries` of the sides and the seams cover
the leaves of the identities of the sources of the sides and of the layer of the sides given by their currents; where
the first items of the target of the map of the form are nodes, these are the identities of the sources and the layer
of the sides of the expansion (`rotNode_layer_eq`), so the entries of the node are apart in the leaves of its expansion
(`rotMapLetterEs_apart`): the premise `hrotMap` of `c1_root_apart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

section Node

variable (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖₀" => r.program
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))

/-- **The letter entries of a node of the map of a rotated form are apart in the leaves of its expansion**, when the
entries of the sides are apart there at the sides and the seams that the construction reads (`hS`, `hScov`), and the
entries of the disc of the map of the form are apart in its leaves (`hJ`). -/
theorem rotMap_extApart_at (hext : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (sidesE : RotSidesEs P) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    {i o tR tL j k : ℕ} (hi : i < r.exprs.length) (hE : r.exprs[i] = .rotMap tR tL j k)
    {lR lL lJ cJ cR cL cLt cRt : List Item × List Item} (hlR : r.exprLegs K tR = some lR)
    (hlL : r.exprLegs K tL = some lL) (hlJ : r.exprLegs K j = some lJ) (hcJ : splitItems 𝐖₀ k lJ.2 = some cJ)
    (hcR : splitItems 𝐖₀ ((itemsWord 𝐖₀ lR.1).length - k) lR.1 = some cR)
    (hc_l : splitItems 𝐖₀ ((itemsWord 𝐖₀ lL.1).length - k) lL.1 = some cL)
    (hcLt : splitItems 𝐖₀ k lL.2 = some cLt) (hcRt : splitItems 𝐖₀ k lR.2 = some cRt)
    {G xJ : CExpr P.R.signature}
    (hxi : Record.xAt Cat K r i = .comp (.tensor (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1)))
        (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))))
      (.comp (.tensor G (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)))
        (.comp (.tensor (Cat.idPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) (.tensor xJ (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1))))
          (.tensor (Cat.capPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)) (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.2 ++ Cat.ports 𝐖₀ cJ.1))))))
    (hjx : Record.xAt Cat K r j = xJ)
    (hS : ∀ (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))),
      rotSidePieces Cat 𝐖₀ leg K i 0 3 𝐘 (itemsWord 𝐖₀ cR.1) (itemsWord 𝐖₀ cRt.2) = some oR →
      rotSidePieces Cat 𝐖₀ leg K i 1 2 𝐘 (itemsWord 𝐖₀ cL.1) (itemsWord 𝐖₀ cLt.2) = some oL →
      seamsOf Cat 𝐖₀ leg cands i oR oL (rotPorts Cat 𝐖₀ cJ.1) 1 ((rotPorts Cat 𝐖₀ cJ.1).length - 1) = some ss →
      InvL extCov (sidesE oR oL ss cJ cR cL cLt cRt o) o (leafCount (Record.xAt Cat K r i)) ∧
      ∀ e ∈ sidesE oR oL ss cJ cR cL cLt cRt o, ∀ y, entryCovers extCov e y →
        (o ≤ y.1 ∧ y.1 < o + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1)))) ∨
        (o + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1))) +
            leafCount (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) ≤ y.1 ∧
          y.1 < o + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1))) +
            leafCount (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) + leafCount G))
    (hJ : InvL extCov (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
      (leafCount (Record.xAt Cat K r j))) :
    InvL extCov (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).1 o (leafCount (Record.xAt Cat K r i)) ∧
      InvL extCov (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).2 o (leafCount (Record.xAt Cat K r i)) := by
  unfold Record.rotMapLetterEs
  simp only [hi, ↓reduceDIte, hE, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt]
  split
  · rename_i oR oL g1 g2
    split
    · rename_i ss hss
      obtain ⟨hSi, hSc⟩ := hS oR oL ss g1 g2 hss
      simp only [Record.childOff, hxi, compressedBase, hjx, leafCount] at hJ ⊢
      simp only [hxi, leafCount] at hSi ⊢
      have hall := rotMapEntries_inv (Cat := Cat) (ws := 𝐖₀) (oR := oR) (oL := oL) (ss := ss)
        (Qp := dualPorts (Cat.ports 𝐖₀ cJ.1)) (Pp := Cat.ports 𝐖₀ cJ.1) (Rest := Cat.ports 𝐖₀ cJ.2) hext
        (o := o) (lS := leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1)))) (lG := leafCount G)
        (lJ := leafCount xJ) (hS := hSi.mono le_rfl (by omega)) (hScov := hSc)
        (hJ := (hJ.mono (by omega) (by omega)).prefL (rotInnerPath oR oL ss (rotPorts Cat 𝐖₀ cJ.1).length))
      have hall' := hall.mono (lo' := o) (len' := leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1))) +
        leafCount (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) +
        (leafCount G + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)) +
          (leafCount (Cat.idPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) +
            (leafCount xJ + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1))) +
            (leafCount (Cat.capPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)) +
              leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.2 ++ Cat.ports 𝐖₀ cJ.1)))))) le_rfl (by omega)
      refine ⟨?_, ?_⟩
      · simp only [Nat.add_assoc] at hall' ⊢
        exact hall'
      · refine InvL.prefL ?_ [Step.tens_l]
        simp only [Nat.add_assoc] at hall' ⊢
        exact hall'
    · exact ⟨InvL.nil _ _, InvL.nil _ _⟩
  · exact ⟨InvL.nil _ _, InvL.nil _ _⟩

end Node

section Sides

variable {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐥" => Record.discLeg Cat K r

set_option maxHeartbeats 4000000 in
/-- **The letter entries of the maps of rotated forms are apart in the leaves of their expansions** (the premise
`hrotMap` of `c1Ext_extApart` and `c1_root_apart`), for the entries `rotSidesEntries` of the sides and the seams read by a
map `g` reading the entries of one letter as `extMapOne`: where the first items of the target of the map of every
rotated form are nodes (`hnodes`), the maps of the rotations have sides (`hrs`), the words of the program are nonempty,
the maps `β⁻¹` of the kit go from the wire and the string to the string and a wire (`hrot`), and the current carried
past a list of ports is the current carried past its string (`htr`). -/
theorem rotMapLetterEs_apart {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hone : ∀ base oT args x, g base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    (hnodes : ∀ (i tR tL j k : ℕ) (lJ cJ : List Item × List Item), r.exprs[i]? = some (ENode.rotMap tR tL j k) →
      r.exprLegs K j = some lJ → splitItems r.program k lJ.2 = some cJ → cJ.1.all (itemIsNode r.program) = true)
    (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M) :
    ∀ (i o : ℕ) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
      (hi : i < r.exprs.length) (tR tL j k : ℕ), r.exprs[i] = .rotMap tR tL j k →
      (r.plusAt Cat (rleg) K i).isSome →
      (∀ a p, WrapChild r.exprs[i] a p →
        Inv3 (c1ExtCov g) (sub a p) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a))) →
      InvL (c1ExtCov g) (Record.rotMapLetterEs Cat K r 𝐥 cands (rotSidesEntries Cat r.program) i o sub).1 o
          (leafCount (Record.xAt Cat K r i)) ∧
        InvL (c1ExtCov g) (Record.rotMapLetterEs Cat K r 𝐥 cands (rotSidesEntries Cat r.program) i o sub).2 o
          (leafCount (Record.xAt Cat K r i)) := by
  intro i o sub hi tR tL j k hE hs hsub
  have hext := c1_cov_one hone
  have he : r.exprs[i]? = some (.rotMap tR tL j k) := by rw [List.getElem?_eq_getElem hi, hE]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, hE] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨xR, -, xL, -, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hcL, cLt, hcLt, cRt, hcRt, rfl⟩ := hc'
  have hn := hnodes i tR tL j k lJ cJ he hlJ hcJ
  have hjx : Record.xAt Cat K r j = xJ := by
    by_cases hj : j < i
    · simp only [hj, ite_true] at hxJ
      simp [Record.xAt, hxJ]
    · simp [hj] at hxJ
  have hxi : Record.xAt Cat K r i =
      .comp (.tensor (Cat.idPorts r.program (Cat.ports r.program (cR.1 ++ cL.1)))
        (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cJ.1))))
      (.comp (.tensor (CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
        (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cL.1 cLt.2 xL))
        (.tensor (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cR.1
          cRt.2 xR) (Cat.idPorts r.program (Cat.ports r.program cLt.2)))) (Cat.idPorts r.program (Cat.ports r.program cJ.1)))
        (.comp (.tensor (Cat.idPorts r.program (dualPorts (Cat.ports r.program cJ.1)))
            (.tensor xJ (Cat.idPorts r.program (Cat.ports r.program cJ.1))))
          (.tensor (Cat.capPorts r.program (Cat.ports r.program cJ.1))
            (Cat.idPorts r.program (Cat.ports r.program cJ.2 ++ Cat.ports r.program cJ.1))))) := by
    simp only [Record.xAt, hc, Option.getD_some]
  have hJ := (hsub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
    (by rw [hE]; exact WrapChild.rotMap)).1
  refine rotMap_extApart_at Cat K r 𝐥 cands hext (rotSidesEntries Cat r.program) sub hi hE hlR hlL hlJ hcJ hcR hcL
    hcLt hcRt hxi hjx ?_ hJ
  intro oR oL ss hppR hppL hss
  obtain ⟨hRs, hLs, hwR, hwL, -⟩ := Record.rotMap_specs (Cat := Cat) (K := K) (r := r) he hlR hlL hlJ hcJ hcR hcL
    hcLt hcRt hppR hppL hrs hne hrot
  obtain ⟨e1, e2⟩ := rotNode_layer_eq Cat htr xR xL hRs hLs hwR hwL
  have hinv := rotSidesEntries_inv Cat r.program hext oR oL ss cJ cR cL cLt cRt o
  have l1 : leafCount (sidesSrcE Cat r.program (sideCurs oR) (sideCurs oL)) =
      leafCount (Cat.idPorts r.program (Cat.ports r.program (cR.1 ++ cL.1))) := by rw [e1]
  have l2 : leafCount (layerE Cat r.program (dualPorts (Cat.ports r.program cJ.1)) (sideCurs oR) (sideCurs oL)) =
      leafCount (CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
        (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cL.1 cLt.2 xL))
        (.tensor (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) cR.1
          cRt.2 xR) (Cat.idPorts r.program (Cat.ports r.program cLt.2)))) := by rw [hn, e2]
  obtain ⟨h1, h2⟩ := hinv
  simp only [rotQp, lc_tensor] at h1
  refine ⟨h1.mono le_rfl ?_, fun e he' y hy => ?_⟩
  · rw [hxi]
    simp only [leafCount] at l2 ⊢
    omega
  · rcases h2 e he' y hy with h | h
    · exact Or.inl ⟨h.1, by omega⟩
    · simp only [rotSidesLeafB, rotQp, lc_tensor] at h
      exact Or.inr ⟨by omega, by omega⟩

end Sides

end SymPlGH.Paper.Section14Composite
