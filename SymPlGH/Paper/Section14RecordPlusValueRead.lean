module

public import SymPlGH.Paper.Section14RecordPlusValueOps

/-!
# Values of the kit read as values of the datum

A value `V` of the kit on strings of wire types is **read as** a value `N` on strings of letters of the datum with the
scalar `s` (`NVal.ReadsN`) when `N` lives on the expansions of the strings of `V` and the entries of `V` are `s` times
those of `N` at the expanded indices. Reading commutes with the operations: tensor products (`readsN_tensor`),
compositions (`readsN_comp`), scalar multiples (`readsN_smul`), identities (`readsN_idOn`), cups and pairings
(`readsN_cupOf`, `readsN_capOf`); and it passes to values that agree on the indices of the strings, of the kit
(`ReadsN.of_eqOn`) or of the datum (`ReadsN.of_eqOn_datum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable (dimE : ℕ → ℕ) (wk : ℕ → Word)

/-- **A value of the kit read as a value of the datum.** -/
def NVal.ReadsN (V : NVal) (s : ℂ) (N : NVal) : Prop :=
  N.src = expandW wk V.src ∧ N.tgt = expandW wk V.tgt ∧ V.ReadsAs (RingHom.id ℂ) dimE wk s N.f

variable {dimE wk}

theorem readsN_tensor {x y Nx Ny : NVal} {sx sy : ℂ} (hx : x.ReadsN dimE wk sx Nx) (hy : y.ReadsN dimE wk sy Ny) :
    (x.tensor y).ReadsN dimE wk (sx * sy) (Nx.tensor Ny) := by
  obtain ⟨hxs, hxt, hx⟩ := hx
  obtain ⟨hys, hyt, hy⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · show Nx.src ++ Ny.src = _
    rw [hxs, hys]; exact (expandW_app _ _).symm
  · show Nx.tgt ++ Ny.tgt = _
    rw [hxt, hyt]; exact (expandW_app _ _).symm
  · have := readsAs_tensor hx hy
    refine this.congr rfl fun o i _ _ => ?_
    show _ = Nx.f _ _ * Ny.f _ _
    rw [hxt, hxs]

theorem readsN_comp {x y Nx Ny : NVal} {sx sy : ℂ} (hxy : x.tgt = y.src) (hx : x.ReadsN dimE wk sx Nx)
    (hy : y.ReadsN dimE wk sy Ny) :
    (NVal.comp (wholeDim dimE wk) x y).ReadsN dimE wk (sx * sy) (NVal.comp dimE Nx Ny) := by
  obtain ⟨hxs, hxt, hx'⟩ := hx
  obtain ⟨hys, hyt, hy'⟩ := hy
  refine ⟨hxs, hyt, ?_⟩
  refine (readsAs_comp hxy hx' hy').congr rfl fun o i _ _ => ?_
  have e : Nx.tgt = Ny.src := by rw [hxt, hys, hxy]
  show _ = (if Nx.tgt = Ny.src then sumOver dimE Nx.tgt _ else 0)
  rw [ite_cond_eq_true _ _ (eq_true e), hxt]

theorem readsN_smul {V N : NVal} {s : ℂ} (c : ℂ) (h : V.ReadsN dimE wk s N) :
    (NVal.smul c V).ReadsN dimE wk (c * s) N :=
  ⟨h.1, h.2.1, readsAs_smul c h.2.2⟩

theorem readsN_idOn (U : Word) : (NVal.idOn U).ReadsN dimE wk 1 (NVal.idOn (expandW wk U)) :=
  ⟨rfl, rfl, readsAs_idOn U⟩

theorem readsN_cupOf (W : Word) : (NVal.cupOf W).ReadsN dimE wk 1 (NVal.cupOf (expandW wk W)) := by
  refine ⟨rfl, ?_, readsAs_cupOf W⟩
  show expandW wk W ++ WordNode.dualWord (expandW wk W) = expandW wk (W ++ WordNode.dualWord W)
  rw [expandW_app, expandW_dual]

theorem readsN_capOf (W : Word) : (NVal.capOf W).ReadsN dimE wk 1 (NVal.capOf (expandW wk W)) := by
  refine ⟨?_, rfl, readsAs_capOf W⟩
  show WordNode.dualWord (expandW wk W) ++ expandW wk W = expandW wk (WordNode.dualWord W ++ W)
  rw [expandW_app, expandW_dual]

theorem NVal.ReadsN.of_eqOn {V V' N : NVal} {s : ℂ} (h : V'.ReadsN dimE wk s N)
    (e : NVal.EqOn (wholeDim dimE wk) V V') : V.ReadsN dimE wk s N := by
  have es := e.1
  have et := e.2.1
  exact ⟨h.1.trans (by rw [es]), h.2.1.trans (by rw [et]), h.2.2.of_eqOn e⟩

theorem NVal.ReadsN.of_eqOn_datum {V N N' : NVal} {s : ℂ} (h : V.ReadsN dimE wk s N) (e : NVal.EqOn dimE N N') :
    V.ReadsN dimE wk s N' := by
  obtain ⟨hs, ht, hf⟩ := h
  obtain ⟨es, et, ef⟩ := e
  refine ⟨es ▸ hs, et ▸ ht, fun o i ho hi => ?_⟩
  rw [hf o i ho hi]
  congr 1
  show N.f _ _ = N'.f _ _
  exact ef _ _ (ht ▸ valid_expandI ho) (hs ▸ valid_expandI hi)

/-- **A closed value**: on the empty strings, the entry of the value is `s` times that of the datum. -/
theorem NVal.ReadsN.closed {V N : NVal} {s : ℂ} (h : V.ReadsN dimE wk s N) (hs : V.src = []) (ht : V.tgt = []) :
    V.f [] [] = s * N.f [] [] := by
  have := h.2.2 [] [] (by rw [ht]; exact List.Forall₂.nil) (by rw [hs]; exact List.Forall₂.nil)
  rw [this, hs, ht]
  rfl

end SymPlGH.Paper.Section14Record
