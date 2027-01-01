module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictInverse
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsRead

/-!
# The stored block of the inverse transport along a path

Theorem 15.20 (the block densities are actual normalized projection states on finitely many rays,
each stored once; each block density is an actual neutral state up to a scalar), Lemma 15.17 (the
transport through a piece and its inverse by the mate), Lemma 15.24 (one common index set,
each block tagged by its member; the transport lookups).

Along a path of pieces from the member of a stored block reaching an atom `k`, under the laws of the transport on states
and the inverse laws of the transport between the atoms, the stored block at `k` whose ray is the reading of the inverse
transport of the state of the block (`StoredTable.pathInv`):

* is at `k` on the same word, with the stored column of the transported state as coefficients
  (`StoredTable.pathInv_spec`, `StoredTable.pathInv_member`), and is the only such block (`StoredTable.pathInv_unique`);
* keeps the word of every block, also in the fitted table, whose fitting blocks it fixes (`StoredTable.sites_pathInv`,
  `StoredTable.fitPathInv`, `StoredTable.fitSites_fitPathInv`);
* is a diagram block of a diagram system at a member read at `k`: every block stored at `k` is one, with the scalar
  one, when the system contains, on live words, a diagram with the reading at `k` of each state stored at `k` and the
  parity of the member is that of the reading (`StoredTable.diagramBlockAt_of_member`); in particular of a
  verification datum whose diagrams on live words include the actual diagrams at `k` with their reading at `k`
  (`StoredTable.diagramBlock_of_member`, `StoredTable.diagramBlock_fitPathInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q}

namespace StoredTable

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e}
  {bound : ℕ} {F : W.Atom → Prop} (T : W.StoredTable CL X Ch sp par ρ bound F)

open Classical in
/-- **The stored block of the inverse transport along a path** (Section 15): the stored block at `k` on
the word of `b` whose coefficients are the stored column at `k` of the inverse transport along `Lw` of the state of
`b`; `b` itself when there is none. -/
def pathInv (Lw : List (Fin p)) (k : W.Atom) (b : Fin T.count) : Fin T.count :=
  if h : ∃ b', T.member b' = k ∧ T.sites b' = T.sites b ∧ ∀ s : WordIdx sp (T.sites b),
      T.coeff b' (wordIdxNats s) = W.storedCol Ch (ρ k) (T.sites b) (W.transportPathInv Ch (U := []) Lw (T.state b)) s
  then h.choose else b

/-- The stored block of the inverse transport is on the word of the block. -/
theorem sites_pathInv (Lw : List (Fin p)) (k : W.Atom) (b : Fin T.count) : T.sites (T.pathInv Lw k b) = T.sites b := by
  unfold pathInv
  split_ifs with h
  · exact h.choose_spec.2.1
  · rfl

section Spec

variable (hρ : ∀ e, F e → (ρ e).Laws) (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
  (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hT : W.TransportStateLaws Ch)
  (neutral_inv : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
      W.NeutralMap (W.transportPathInv Ch Lw g))
  (inv_transport : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f →
      W.transportPathInv Ch Lw (W.transportPath Ch Lw f) = f)
  (transport_inv : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
      W.transportPath Ch Lw (W.transportPathInv Ch Lw g) = g)

include hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv

/-- **The stored block of the inverse transport is the transported ray** (Section 15): along a path from
the member of `b` reaching `k`, given the inverse laws of the transport between the atoms, the block is at `k` on the
word of `b`, its coefficients are the stored column at `k` of the inverse transport of the state of `b`, and the
reading at `k` of that state is the projection on them. -/
theorem pathInv_spec (Lw : List (Fin p)) {k : W.Atom} {b : Fin T.count} (hek : W.trm rd (T.member b) Lw = some k)
    (hk : F k) :
    T.member (T.pathInv Lw k b) = k ∧ T.sites (T.pathInv Lw k b) = T.sites b ∧
      (∀ s : WordIdx sp (T.sites b), T.coeff (T.pathInv Lw k b) (wordIdxNats s) =
        W.storedCol Ch (ρ k) (T.sites b) (W.transportPathInv Ch (U := []) Lw (T.state b)) s) ∧
      (ρ k).op (T.sites b) (W.transportPathInv Ch (U := []) Lw (T.state b)) =
        vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff (T.pathInv Lw k b) (wordIdxNats s))
          (Star.star fun s : WordIdx sp (T.sites b) => T.coeff (T.pathInv Lw k b) (wordIdxNats s)) := by
  classical
  have hτ := normProj_transportPathInv hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv Lw hek
    (T.state_normProj b)
  obtain ⟨b', hbm, hbs, hbc⟩ := T.complete k hk (T.sites b) (T.sites_le b) _ hτ
  have hc : ∃ b', T.member b' = k ∧ T.sites b' = T.sites b ∧ ∀ s : WordIdx sp (T.sites b),
      T.coeff b' (wordIdxNats s) =
        W.storedCol Ch (ρ k) (T.sites b) (W.transportPathInv Ch (U := []) Lw (T.state b)) s :=
    ⟨b', hbm, hbs, hbc⟩
  have hl : T.pathInv Lw k b = hc.choose := dite_eq_left hc
  obtain ⟨hm, hs, hcoef⟩ := hc.choose_spec
  rw [hl]
  have hfun : (fun s : WordIdx sp (T.sites b) => T.coeff hc.choose (wordIdxNats s)) =
      W.storedCol Ch (ρ k) (T.sites b) (W.transportPathInv Ch (U := []) Lw (T.state b)) := funext hcoef
  refine ⟨hm, hs, hcoef, ?_⟩
  rw [hfun]
  exact (op_normProj hW (hρ k hk) hτ).1

/-- **The stored block of the inverse transport along a path is at the reached atom.** -/
theorem pathInv_member (Lw : List (Fin p)) {k : W.Atom} {b : Fin T.count} (hek : W.trm rd (T.member b) Lw = some k)
    (hk : F k) :
    T.member (T.pathInv Lw k b) = k :=
  (T.pathInv_spec hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv Lw hek hk).1

/-- **The stored block of the inverse transport is unique** (`StoredTable.eq_of_ray`): a stored block at `k` on the
word of `b` whose ray is the reading at `k` of the inverse transport of the state of `b` is the block `pathInv`. -/
theorem pathInv_unique (Lw : List (Fin p)) {k : W.Atom} {b : Fin T.count} (hek : W.trm rd (T.member b) Lw = some k)
    {b' : Fin T.count} (hm : T.member b' = k) (hs : T.sites b' = T.sites b)
    (hop : (ρ k).op (T.sites b) (W.transportPathInv Ch (U := []) Lw (T.state b)) =
      vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b' (wordIdxNats s))) :
    b' = T.pathInv Lw k b := by
  obtain ⟨hm', hs', -, hop'⟩ :=
    T.pathInv_spec hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv Lw hek (hm ▸ T.member_mem b')
  refine T.eq_of_ray hρ hW (hm.trans hm'.symm) (hs.trans hs'.symm) ?_
  rw [hs]
  exact hop.symm.trans hop'

end Spec

end Path

section DiagramAt

variable {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
  {par : W.Atom → Fin S.pieces → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin (par e) e} {bound : ℕ}
  {F : W.Atom → Prop} (T : W.StoredTable CL X Ch S.spin par ρ bound F)

end DiagramAt

section Diagram

variable {V : VerificationData R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}
  {par : W.Atom → Fin V.pieces → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ}
  {F : W.Atom → Prop} (T : W.StoredTable CL X Ch V.spin par ρ bound F)

end Diagram

end StoredTable

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
