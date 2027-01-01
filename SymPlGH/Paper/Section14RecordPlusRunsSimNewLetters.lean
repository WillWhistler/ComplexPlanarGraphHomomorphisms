module

public import SymPlGH.Paper.Section14RecordPlusRunsSimOcc

/-!
# Simulations with new letters on the simulating side

A simulation with no new letters, `A` by `B`, is one with the new letters `N` of `B` and their preimages in `A`, when
`N` is closed along the runs of `B` (`RunSim.withNew`); for the occurrences, when moreover no occurrence letter of `B`
and no letter of the source or the target of `B` is new (`OccSim.withNew`). An expression simulates itself with any
set of new letters closed along its runs (`RunSim.reflN`, `OccSim.reflN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section NewLetters

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ}
  {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock}

/-- **An expression simulates itself** with any set of new letters closed along its joins. -/
theorem RunSim.reflN (A : CExpr S) (N : ℕ × ℕ → Prop) (hN : ∀ x y, JoinsAt W A 0 x y → (N x ↔ N y)) :
    RunSim W A A id N N where
  closedA := hN
  closedB := hN
  letter x hx hn := ⟨hx, hn⟩
  backNew x hx hn := ⟨hx, hn⟩
  joinBack x y hj _ := Relation.EqvGen.rel _ _ hj
  lift := ⟨id, fun c d hj _ => Relation.EqvGen.rel _ _ hj, fun _ _ _ => Relation.EqvGen.refl _⟩
  src := by simp
  tgt := by simp

/-- **An expression simulates its own occurrences** with any set of new letters away from its occurrence letters. -/
theorem OccSim.reflN (A : CExpr S) (N : ℕ × ℕ → Prop)
    (hocc : ∀ q, GO q → ∀ p x, OccLetter W A (addr q) p x → ¬ N x) :
    OccSim W A A id N N addr GO GB (fun _ => id) (fun _ => id) where
  occ q hq p x hx := ⟨hocc q hq p x hx, x, hx, Relation.EqvGen.refl _⟩
  occNewB := hocc
  block _ _ _ h := h
  step _ _ _ _ h1 h2 h3 := Relation.EqvGen.rel _ _ ⟨h1, h2, h3⟩
  backFwd _ _ _ _ := Relation.EqvGen.refl _
  tgtBlock _ _ _ β _ hβ hks := ⟨β, hβ, hks, Relation.EqvGen.refl _⟩
  srcBlock _ _ _ β _ hβ hks := ⟨β, hβ, hks, Relation.EqvGen.refl _⟩

theorem filter_map_keep (l : List ((ℕ × ℕ) × Bool)) (back : ℕ × ℕ → ℕ × ℕ) (N : ℕ × ℕ → Prop) :
    (l.filter (keepP (fun x => N (back x)))).map (fun vb => back vb.1) =
      (l.map (fun vb => back vb.1)).filter (fun y => !decide (N y)) := by
  rw [List.filter_map]; rfl

theorem filter_map_keep_fst (l : List ((ℕ × ℕ) × Bool)) (N : ℕ × ℕ → Prop) :
    (l.filter (keepP N)).map Prod.fst = (l.map Prod.fst).filter (fun y => !decide (N y)) := by
  rw [List.filter_map]; rfl

/-- **A simulation without new letters, with the new letters `N` of `B` and their preimages.** -/
theorem RunSim.withNew (h : RunSim W A B back (fun _ => False) (fun _ => False)) (N : ℕ × ℕ → Prop)
    (hN : ∀ x y, JoinsAt W B 0 x y → (N x ↔ N y)) : RunSim W A B back (fun x => N (back x)) N := by
  have es := h.src
  have et := h.tgt
  rw [filt_false, filt_false] at es et
  obtain ⟨ℓ, hj, hb⟩ := h.lift
  refine ⟨fun x y hxy => eqvGen_closed_iff hN (h.joinBack x y hxy id), hN, fun x hx hn => ⟨(h.letter x hx id).1, hn⟩,
    fun x hx hn => ⟨(h.backNew x hx id).1, hn⟩, fun x y hxy _ => h.joinBack x y hxy id,
    ⟨ℓ, fun c d hcd _ => hj c d hcd id, fun x hx _ => hb x hx id⟩, ?_, ?_⟩
  · rw [filter_map_keep, es, filter_map_keep_fst]
  · rw [filter_map_keep, et, filter_map_keep_fst]

theorem LiftC.withNew {ℓ : ℕ × ℕ → ℕ × ℕ}
    (hj : ∀ c d, JoinsAt W B 0 c d → LinkedAt W A 0 (ℓ c) (ℓ d))
    (hb : ∀ x, LetterAt W A 0 x → LinkedAt W A 0 x (ℓ (back x)))
    (hl : ∀ y, LJ W B y → LJ W A (ℓ y)) (hℓ : ∀ y, back (ℓ y) = y) (N : ℕ × ℕ → Prop) :
    LiftC (W := W) A B back (fun x => N (back x)) N :=
  ⟨ℓ, fun c d hcd _ => hj c d hcd, fun x hx _ => hb x hx, fun y hy hn => ⟨hl y hy, by show ¬ N (back (ℓ y)); rw [hℓ]; exact hn⟩⟩

theorem tgtN_of_none {E : CExpr S} {N : ℕ × ℕ → Prop} (h : ∀ vb ∈ runTgt W E 0, ¬ N vb.1) :
    tgtN W E N = tgtN W E (fun _ => False) := by
  unfold tgtN; rw [filt_false, List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, h vb hvb])]

theorem srcN_of_none {E : CExpr S} {N : ℕ × ℕ → Prop} (h : ∀ vb ∈ runSrc W E 0, ¬ N vb.1) :
    srcN W E N = srcN W E (fun _ => False) := by
  unfold srcN; rw [filt_false, List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, h vb hvb])]

/-- **The occurrences of a simulation without new letters, with the new letters `N` of `B`**, when no occurrence
letter of `B` at the nodes `GO` and no letter of the source or the target of `B` or of its image in `A` is new. -/
theorem OccSim.withNew (h : OccSim W A B back (fun _ => False) (fun _ => False) addr GO GB bB bF)
    (N : ℕ × ℕ → Prop) (hN : ∀ x y, JoinsAt W B 0 x y → (N x ↔ N y))
    (hGO : ∀ q, GO q → ∀ p y, OccLetter W B (addr q) p y → ¬ N y)
    (htB : ∀ vb ∈ runTgt W B 0, ¬ N vb.1) (hsB : ∀ vb ∈ runSrc W B 0, ¬ N vb.1)
    (htA : ∀ vb ∈ runTgt W A 0, ¬ N (back vb.1)) (hsA : ∀ vb ∈ runSrc W A 0, ¬ N (back vb.1)) :
    OccSim W A B back (fun x => N (back x)) N addr GO GB bB bF := by
  have eTB := tgtN_of_none htB
  have eSB := srcN_of_none hsB
  have eTA := tgtN_of_none (N := fun x => N (back x)) htA
  have eSA := srcN_of_none (N := fun x => N (back x)) hsA
  refine ⟨fun q hq p x hx => ?_, hGO, h.block, h.step, h.backFwd, fun q hq hp β ks hβ hks => ?_,
    fun q hq hp β ks hβ hks => ?_⟩
  · obtain ⟨-, y, hy, hl⟩ := h.occ q hq p x hx
    exact ⟨fun hn => hGO q hq p y hy ((eqvGen_closed_iff hN hl).mpr hn), y, hy, hl⟩
  · rw [eTB] at hks
    obtain ⟨D, hD, hDk, hDc⟩ := h.tgtBlock q hq hp β ks hβ hks
    exact ⟨D, hD, by rw [eTA]; exact hDk, hDc⟩
  · rw [eSB] at hks
    obtain ⟨D, hD, hDk, hDc⟩ := h.srcBlock q hq hp β ks hβ hks
    exact ⟨D, hD, by rw [eSA]; exact hDk, hDc⟩

end NewLetters

end SymPlGH.Paper.Section14Record
