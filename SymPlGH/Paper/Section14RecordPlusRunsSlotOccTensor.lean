module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotExpr
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPortBlocks

/-!
# The occurrences in the ports of a factor of a juxtaposition (Lemma 14.40, the occurrences)

A content `x` of a face `f₀` of a record `s₀` whose ports carry their occurrences at the sides of the reading `S` or
at old occurrences of `x` at its target (`Record.SlotOcc`) keeps this as a factor of a juxtaposition in the content
of the face `m` of a record `s` with the same program: the sides go over by a renaming of the slots that the sides of
the two records match, the old occurrences in `x` become occurrences in the juxtaposition, moved by the leaves of the
first factor when `x` is the second one (`Record.SlotOcc.tensorLeft`, `Record.SlotOcc.tensorRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Tensor

variable {s₀ s : Record} {f₀ m : ℕ} {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} (g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
  (hp : s.program = s₀.program) (hm : m < s.faces.length)
  (hside : ∀ q κ c sd, Record.SideOcc Cat s₀ q κ c sd →
    Record.SideOcc Cat s q (g (κ, c, 0)).1 (g (κ, c, 0)).2.1 sd ∧ ∀ k, g (κ, c, k) = ((g (κ, c, 0)).1, (g (κ, c, 0)).2.1, k))
include hp hm hside

omit hm hside in
theorem itemLen_congr_prog : Record.itemLen Cat s = Record.itemLen Cat s₀ := by
  funext q; unfold Record.itemLen; rw [hp]

/-- **A content as the second factor of a juxtaposition keeps the occurrences of its ports.** -/
theorem Record.SlotOcc.tensorRight {A : CExpr P.R.signature}
    (htag : Record.nodeTagged Cat K s (Record.faceContent s m) =
      .tensor A (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)))
    (h : Record.SlotOcc Cat K s₀ W S
      ((tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) 0).map
        (WPos.content f₀))) :
    Record.SlotOcc Cat K s W (S.map g)
      (((tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) 0).map
        (shiftL (leafCount A))).map (WPos.content m)) := by
  have hL := itemLen_congr_prog (Cat := Cat) hp
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [List.length_map, h1, hp], by simp only [List.length_map] at h2 ⊢; exact h2, ?_⟩
  intro q hq hpos L w R hW kd hk
  rw [hp] at hq hk ⊢
  rw [hL] at hpos ⊢
  rcases h3 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
  · obtain ⟨hs', hg⟩ := hside q κ c sd hs
    refine .inl ⟨_, _, sd, hs', fun p hp' => ?_⟩
    rw [List.getElem?_map, hS p hp', Option.map_some, hg]
  · right
    have hf : f = f₀ := by
      have e := hT 0 hpos
      rw [List.getElem?_map] at e
      simp only [Record.wLetter] at e
      cases hx : (tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) 0)[
          Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd 0]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, WPos.content.injEq] at e
        exact e.1.symm
    subst hf
    refine ⟨m, shiftB (leafCount A) X, ⟨hm, ?_⟩, fun p hp' => ?_⟩
    · rw [htag, hp]; exact occAt_tensor_right0 hX.2
    · have e := hT p hp'
      rw [List.getElem?_map] at e ⊢
      rw [List.getElem?_map]
      cases hx : (tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f)) 0)[
          Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, Record.wLetter, WPos.content.injEq] at e ⊢
        simp only [Record.wLetter, hp, blockLetter_shift, e.2, and_self]

/-- **A content as the first factor of a juxtaposition keeps the occurrences of its ports.** -/
theorem Record.SlotOcc.tensorLeft {B : CExpr P.R.signature}
    (htag : Record.nodeTagged Cat K s (Record.faceContent s m) =
      .tensor (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) B)
    (h : Record.SlotOcc Cat K s₀ W S
      ((tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) 0).map
        (WPos.content f₀))) :
    Record.SlotOcc Cat K s W (S.map g)
      ((tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) 0).map
        (WPos.content m)) := by
  have hL := itemLen_congr_prog (Cat := Cat) hp
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [List.length_map, h1, hp], by simp only [List.length_map] at h2 ⊢; exact h2, ?_⟩
  intro q hq hpos L w R hW kd hk
  rw [hp] at hq hk ⊢
  rw [hL] at hpos ⊢
  rcases h3 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
  · obtain ⟨hs', hg⟩ := hside q κ c sd hs
    refine .inl ⟨_, _, sd, hs', fun p hp' => ?_⟩
    rw [List.getElem?_map, hS p hp', Option.map_some, hg]
  · right
    have hf : f = f₀ := by
      have e := hT 0 hpos
      rw [List.getElem?_map] at e
      simp only [Record.wLetter] at e
      cases hx : (tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f₀)) 0)[
          Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd 0]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, WPos.content.injEq] at e
        exact e.1.symm
    subst hf
    refine ⟨m, X, ⟨hm, ?_⟩, fun p hp' => ?_⟩
    · rw [htag, hp]; exact occAt_tensor_left0 hX.2
    · have e := hT p hp'
      rw [List.getElem?_map] at e ⊢
      cases hx : (tgtL (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s₀ (Record.faceContent s₀ f)) 0)[
          Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, Record.wLetter, WPos.content.injEq] at e ⊢
        simp only [Record.wLetter, hp, e.2, and_self]

end Tensor


section Blocks

variable {r : Record} {m : ℕ} (hm : m < r.faces.length)
include hm

/-- **A first factor carrying the occurrences of its ports at its target covers them** in the juxtaposition. -/
theorem Record.SlotOcc.of_portBlocks_left {A B : CExpr P.R.signature} {t : List Item} {S : List (ℕ × ℕ × ℕ)}
    (htag : Record.nodeTagged Cat K r (Record.faceContent r m) = .tensor A B)
    (hS : S.length = Cat.pLen r.program (Cat.ports r.program t))
    (hT : (tgtL (Cat.plusProgram r.program) A 0).length = S.length)
    (hPB : ∀ q < r.program.length, PortBlocks Cat r.program A (Cat.ports r.program t) (Cat.flatAddr r.program q)) :
    Record.SlotOcc Cat K r (Cat.ports r.program t) S
      ((tgtL (Cat.plusProgram r.program) A 0).map (WPos.content m)) := by
  refine ⟨hS, by rw [List.length_map, hT], fun q hq _ L w R hW kd hk => .inr ?_⟩
  obtain ⟨TB, ⟨-, -, hTB, hlet⟩⟩ := hPB q hq L w R kd hW hk
  refine ⟨m, TB, ⟨hm, by rw [htag]; exact occAt_tensor_left0 hTB⟩, fun p hp => ?_⟩
  have hlen := itemLen_eq_qLen (Cat := Cat) (r := r) hq
  have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    show p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length; rw [← hlen]; exact hp
  have e : occPos (Record.itemLen Cat r q) kd p = Cat.occPos r.program (Cat.flatAddr r.program q) kd p := by
    unfold occPos PlusCatalogue.occPos PlusCatalogue.qLen; rw [hlen]
  rw [e, List.getElem?_map, hlet p hp']
  rfl

/-- **A second factor carrying the occurrences of its ports at its target covers them** in the juxtaposition. -/
theorem Record.SlotOcc.of_portBlocks_right {A B : CExpr P.R.signature} {t : List Item} {S : List (ℕ × ℕ × ℕ)}
    (htag : Record.nodeTagged Cat K r (Record.faceContent r m) = .tensor A B)
    (hS : S.length = Cat.pLen r.program (Cat.ports r.program t))
    (hT : (tgtL (Cat.plusProgram r.program) B 0).length = S.length)
    (hPB : ∀ q < r.program.length, PortBlocks Cat r.program B (Cat.ports r.program t) (Cat.flatAddr r.program q)) :
    Record.SlotOcc Cat K r (Cat.ports r.program t) S
      (((tgtL (Cat.plusProgram r.program) B 0).map (shiftL (leafCount A))).map (WPos.content m)) := by
  refine ⟨hS, by rw [List.length_map, List.length_map, hT], fun q hq _ L w R hW kd hk => .inr ?_⟩
  obtain ⟨TB, ⟨-, -, hTB, hlet⟩⟩ := hPB q hq L w R kd hW hk
  refine ⟨m, shiftB (leafCount A) TB, ⟨hm, by rw [htag]; exact occAt_tensor_right0 hTB⟩, fun p hp => ?_⟩
  have hlen := itemLen_eq_qLen (Cat := Cat) (r := r) hq
  have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    show p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length; rw [← hlen]; exact hp
  have e : occPos (Record.itemLen Cat r q) kd p = Cat.occPos r.program (Cat.flatAddr r.program q) kd p := by
    unfold occPos PlusCatalogue.occPos PlusCatalogue.qLen; rw [hlen]
  rw [e, List.getElem?_map, List.getElem?_map, hlet p hp']
  simp only [Option.map_some, Record.wLetter, blockLetter_shift]

end Blocks

end SymPlGH.Paper.Section14Record
