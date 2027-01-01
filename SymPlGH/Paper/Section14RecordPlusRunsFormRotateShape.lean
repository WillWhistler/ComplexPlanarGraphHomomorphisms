module

public import SymPlGH.Paper.Section14RecordPlusRunsFormPrefixRuns
public import SymPlGH.Paper.Section14RecordPlusRunsSimSidePath

/-!
# Markers, rebracketing and suffixes for the runs of new letters

The identities, cups and caps of ports, the transports and the bent side have no markers (`markers_idPorts`,
`markers_transF`, `markers_bentSide`, ...). The ends and starts of the runs of new letters (`RunsShape`) do not depend on
the bracketing of a composite (`RunsShape.congr_a`), and pass to a composite `A ; Q` when no new letter of `A` stands in
its target and `Q` has no markers (`RunsShape.compSuffix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Markers

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem markers_comp_nil {f g : CExpr P.R.signature} (hf : markers f = []) (hg : markers g = []) :
    markers (CExpr.comp f g) = [] := by rw [markers_comp, hf, hg]; rfl

theorem markers_tensor_nil {f g : CExpr P.R.signature} (hf : markers f = []) (hg : markers g = []) :
    markers (CExpr.tensor f g) = [] := by rw [markers_tensor, hf, hg]; rfl

theorem markers_identity (w : ℕ × Bool) : markers (CExpr.identity (S := P.R.signature) w) = [] := rfl
theorem markers_cup (w : ℕ × Bool) : markers (CExpr.cup (S := P.R.signature) w) = [] := rfl
theorem markers_cap (w : ℕ × Bool) : markers (CExpr.cap (S := P.R.signature) w) = [] := rfl
theorem markers_read (z : Fin P.R.letters) : markers (CExpr.read (S := P.R.signature) z) = [] := rfl

theorem markers_table_false (l : ℕ) {s : ℕ × Bool} (t : ℕ × Bool) (hs : s.2 = false) :
    markers (CExpr.table (S := P.R.signature) l s t) = [] := by
  simp [markers, leavesFrom, hs]

theorem markers_idPorts : ∀ (L : List (ℕ × Bool)), markers (Cat.idPorts ws L) = []
  | [] => rfl
  | [_] => rfl
  | _ :: b :: L => markers_tensor_nil rfl (markers_idPorts (b :: L))

theorem markers_cupPorts : ∀ (L : List (ℕ × Bool)), markers (Cat.cupPorts ws L) = []
  | [] => rfl
  | [_] => rfl
  | _ :: b :: L => markers_comp_nil rfl (markers_tensor_nil rfl (markers_tensor_nil (markers_cupPorts (b :: L)) rfl))

theorem markers_capPorts : ∀ (L : List (ℕ × Bool)), markers (Cat.capPorts ws L) = []
  | [] => rfl
  | [_] => rfl
  | _ :: b :: L => markers_comp_nil (markers_tensor_nil (markers_idPorts _) (markers_tensor_nil rfl (markers_idPorts _)))
      (markers_capPorts (b :: L))

theorem markers_transB (a : ℕ × Bool) (M : ℕ) : markers (Cat.transB ws a M) = [] :=
  markers_comp_nil (markers_table_false _ _ rfl) (markers_tensor_nil rfl rfl)

theorem markers_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), markers (Cat.transF ws D M) = []
  | [], _ => rfl
  | [a], M => markers_transB a M
  | a :: b :: L, M => markers_comp_nil (markers_tensor_nil rfl (markers_transF (b :: L) M))
      (markers_tensor_nil (markers_transB a _) (markers_idPorts _))

theorem markers_bentSide (D : List (ℕ × Bool)) (N M : ℕ) : markers (Cat.bentSide ws D N M) = [] :=
  markers_comp_nil (markers_tensor_nil rfl (markers_tensor_nil (markers_idPorts D) rfl))
    (markers_comp_nil (markers_tensor_nil rfl (markers_tensor_nil (markers_transF D M) rfl))
      (markers_tensor_nil rfl (markers_tensor_nil (markers_idPorts D) rfl)))

end Markers

section Shape

variable {P : PlusData} {W : WordProgram}

theorem newC_assoc (a b : ℕ) (A B C : ℕ × ℕ → Prop) :
    newC a A (newC b B C) = newC (a + b) (newC a A B) C := by
  funext x
  unfold newC
  by_cases h1 : x.1 < a
  · simp [h1, show x.1 < a + b by omega]
  · by_cases h2 : x.1 < a + b
    · simp [h1, h2, unshiftL, show x.1 - a < b by omega]
    · simp [h1, h2, unshiftL, show ¬ x.1 - a < b by omega, Nat.sub_sub]

theorem RunsShape.none (A : CExpr P.R.signature) (st : ℕ → Bool) : RunsShape W A (fun _ => False) st :=
  ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩

/-- **The ends and the starts of the runs of new letters do not depend on the bracketing.** -/
theorem RunsShape.congr_a {A A' : CExpr P.R.signature} {N : ℕ × ℕ → Prop} {st : ℕ → Bool} (hS : SameRuns W A A')
    (h : RunsShape W A N st) : RunsShape W A' N st := by
  have hm : markers A' = markers A := by unfold markers; rw [hS.leaves]
  have hl := hS.letterAt
  have hk := hS.linkedAt
  have hv : ∀ p : RunEndPt, p.Valid W A' ↔ p.Valid W A := by
    intro p; cases p <;> simp [RunEndPt.Valid, hm, hS.src]
  have hlt : ∀ p : RunEndPt, p.letter W A' = p.letter W A := by
    intro p; cases p <;> simp [RunEndPt.letter, hS.src]
  have hrl : RunLinked W A' = RunLinked W A := hk
  have hss : ∀ a, SrcStart W A' st a ↔ SrcStart W A st a := by
    intro a; unfold SrcStart; rw [hS.src, hm, hrl]
  refine ⟨fun x hx hn => ?_, fun x hx hn => ?_⟩
  · rw [hl] at hx
    obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h.ends x hx hn
    refine ⟨a, b, hab, (hv a).mpr ha, (hv b).mpr hb, by rw [hk, hlt]; exact hla, by rw [hk, hlt]; exact hlb,
      fun c hc hlc => hu c ((hv c).mp hc) (by rw [hk, hlt] at hlc; exact hlc)⟩
  · rw [hl] at hx
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := h.start x hx hn
    refine ⟨a, ⟨?_, by rw [hk]; exact hla⟩, fun a' ⟨ha', hla'⟩ => hu a' ⟨?_, by rw [hk] at hla'; exact hla'⟩⟩
    · rcases ha with h' | h'
      · exact .inl (by rw [hm]; exact h')
      · exact .inr ((hss a).mpr h')
    · rcases ha' with h' | h'
      · exact .inl (by rw [hm] at h'; exact h')
      · exact .inr ((hss a').mp h')

/-- The runs of new letters of `A` stay in `A` in `A ; Q`, when no new letter stands in the target of `A`. -/
theorem linkedAt_suffix_of {A Q : CExpr P.R.signature} {N : ℕ × ℕ → Prop} (hN : ∀ x y, JoinsAt W A 0 x y → (N x ↔ N y))
    (ht : ∀ vb ∈ runTgt W A 0, ¬ N vb.1) {x : ℕ × ℕ} (hx : N x) (hxl : x.1 < leafCount A) {y : ℕ × ℕ}
    (h : LinkedAt W (.comp A Q) 0 x y) : y.1 < leafCount A ∧ LinkedAt W A 0 x y := by
  refine (eqvGen_closed (fun z => z.1 < leafCount A ∧ LinkedAt W A 0 x z) ?_ ?_ h).mp ⟨hxl, Relation.EqvGen.refl _⟩
  · intro c d hcd ⟨hc, hc'⟩
    rcases joinsAt_comp0 A Q hcd with ⟨-, h2, hj⟩ | ⟨h1, -, -⟩ | ⟨k, α, β, y₀, hx', -, rfl⟩
    · exact ⟨h2, hc'.trans' (Relation.EqvGen.rel _ _ hj)⟩
    · omega
    · exact absurd ((eqvGen_closed_iff hN hc').mp hx) (ht _ (List.mem_of_getElem? hx'))
  · intro c d hcd ⟨hd, hd'⟩
    rcases joinsAt_comp0 A Q hcd with ⟨h1, -, hj⟩ | ⟨-, h2, -⟩ | ⟨k, α, β, y₀, -, -, rfl⟩
    · exact ⟨h1, hd'.trans' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
    · omega
    · simp [shiftL] at hd

/-- **The runs of new letters pass to a composite `A ; Q`** when no new letter stands in the target of `A` and `Q` has
no markers. -/
theorem RunsShape.compSuffix {A Q : CExpr P.R.signature} {N : ℕ × ℕ → Prop} {st : ℕ → Bool} (h : RunsShape W A N st)
    (hN : ∀ x y, JoinsAt W A 0 x y → (N x ↔ N y)) (ht : ∀ vb ∈ runTgt W A 0, ¬ N vb.1) (hQ : markers Q = []) :
    RunsShape W (.comp A Q) (newC (leafCount A) N (fun _ => False)) st := by
  have hm : markers (CExpr.comp A Q) = markers A := by rw [markers_comp, hQ]; simp
  have mlt : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers A → e.1 < leafCount A := fun he => by
    obtain ⟨l, s, t, hl⟩ := mem_markers_leaf he
    have := leavesFrom_bound A 0 _ hl; omega
  have slt : ∀ {a : ℕ × ℕ} {b : Bool}, (a, b) ∈ runSrc W A 0 → a.1 < leafCount A := fun h => by
    have := letterAt_range (runSrc_letter (ws := W) A 0 _ h); simpa using this.2
  have hv : ∀ p : RunEndPt, p.Valid W (.comp A Q) ↔ p.Valid W A := by
    intro p; cases p <;> simp [RunEndPt.Valid, hm, runSrc]
  have hlt : ∀ p : RunEndPt, p.letter W (.comp A Q) = p.letter W A := by
    intro p; cases p <;> simp [RunEndPt.letter, runSrc]
  have newOf : ∀ {x : ℕ × ℕ}, newC (leafCount A) N (fun _ => False) x → x.1 < leafCount A ∧ N x := by
    intro x hx
    by_cases hl : x.1 < leafCount A
    · exact ⟨hl, by rwa [newC_lt hl] at hx⟩
    · rw [← shiftL_unshiftL (not_lt.mp hl), newC_shift] at hx; exact hx.elim
  refine ⟨fun x hx hn => ?_, fun x hx hn => ?_⟩
  · obtain ⟨hl, hn⟩ := newOf hn
    have hxA : LetterAt W A 0 x := by
      rcases (runLetter_comp0 W A Q x).mp hx with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · omega
    have L := fun {y : ℕ × ℕ} (hy : LinkedAt W (.comp A Q) 0 x y) => linkedAt_suffix_of hN ht hn hl hy
    obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h.ends x hxA hn
    exact ⟨a, b, hab, (hv a).mpr ha, (hv b).mpr hb, by rw [hlt]; exact hla.comp_left,
      by rw [hlt]; exact hlb.comp_left, fun c hc hlc => hu c ((hv c).mp hc) (by rw [hlt] at hlc; exact (L hlc).2)⟩
  · obtain ⟨hl, hn⟩ := newOf hn
    have hxA : LetterAt W A 0 x := by
      rcases (runLetter_comp0 W A Q x).mp hx with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · omega
    have L := fun {y : ℕ × ℕ} (hy : LinkedAt W (.comp A Q) 0 x y) => linkedAt_suffix_of hN ht hn hl hy
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := h.start x hxA hn
    refine ⟨a, ⟨?_, hla.comp_left⟩, fun a' ⟨ha', hla'⟩ => hu a' ⟨?_, (L hla').2⟩⟩
    · rcases ha with h' | ⟨hs, hno⟩
      · exact .inl (by rw [hm]; exact h')
      · refine .inr ⟨hs, fun e he hst hle => ?_⟩
        rw [hm] at he
        have hxa : LinkedAt W (.comp A Q) 0 x (e.1, 0) := hla.comp_left.trans' hle
        have := (L hxa).2
        exact hno e he hst ((show LinkedAt W A 0 x a from hla).symm'.trans' this)
    · rcases ha' with h' | ⟨hs, hno⟩
      · exact .inl (by rw [hm] at h'; exact h')
      · exact .inr ⟨hs, fun e he hst hle => hno e (by rw [hm]; exact he) hst
          (LinkedAt.comp_left (show LinkedAt W A 0 a' (e.1, 0) from hle))⟩

end Shape

end SymPlGH.Paper.Section14Record
