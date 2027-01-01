module

public import SymPlGH.Even.Direct.Tag3.Tag3ChordPorts
public import SymPlGH.Even.Direct.White.WhiteBigonChordConfig

/-!
# The clearing of a white bigon reads it as one chord

See Theorem 14.10. After the clearing (`tag3ClearD`) the white bigon is read as one chord
(`ChordAt`): the stem of the deleted `P` is one strip read from the root, outer `Y` ribbon `e₁`, inner `u`; the stem of
the deleted `Q` one strip read from the corner, inner `w`, outer `e₃`; the stems of the surviving corners are bare; the
deleted corners have no fringe leaf; the interior is the list of the old nodes joined to `u` or `w`, whose ports are its
own ribbons twice and `u`, `w` once (`bigonInterior_ports`). Every node of the interior is joined to `u` or `w` through
the interior (`bigonInterior_attached`, `tag3ClearD_chord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 1600000 in
/-- **The clearing of a white bigon reads it as one chord** (Theorem 14.10). -/
theorem tag3ClearD_chord (M : LiveMap) (D₀ : ClearData) (hW : D₀.Written T M) (hF : D₀.Faces T M) {d : ℕ}
    (bg : M.WhiteBigonAt d) (b e₀ : ℕ) (slots : SlotsBelow b 0 D₀.m) (empty : D₀.m.1.word e₀ = [])
    (helen : e₀ < D₀.m.1.length) (ws : WordProgram) (pre : ∃ more, D₀.m.1 = ws ++ more) (dsx bsx : List ℕ)
    (hx : D₀.legs (M.vertex (M.face (M.bigonQ d))) = bsx.map D₀.root)
    (rx : bsx.IsRotated (M.face (M.bigonQ d) :: dsx))
    (hdsx : (M.face (M.bigonQ d) :: dsx).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonQ d))))
    (adjx : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonQ d) :: dsx = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lastx : ∀ z, dsx.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonQ d))
    (dsy bsy : List ℕ) (hy : D₀.legs (M.vertex (M.face (M.bigonP d))) = bsy.map D₀.root)
    (ry : bsy.IsRotated (M.face (M.bigonP d) :: dsy))
    (hdsy : (M.face (M.bigonP d) :: dsy).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonP d))))
    (adjy : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonP d) :: dsy = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lasty : ∀ z, dsy.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonP d)) :
    let D := T.tag3ClearD M D₀ d b e₀ dsx dsy
    let u := sweepName b 5 4
    let w := T.tag3ClearW M D₀ d b e₀ dsx dsy
    let Oold := bigonInterior D.old u w
    T.StepFacts ws M D₀ D b 8 e₀ (T.tag3ClearEvents M D₀ d b e₀ dsx dsy) ∧
      ChordAt M D.old D.stem D.fringe d (sweepName b 5 3) u w (T.tag3ClearE₃ M D₀ d b e₀ dsx dsy)
        (bigonIO Oold u w) Oold ∧
      (∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1) := by
  intro D u w Oold
  obtain ⟨facts, stemP, stemQ, bareP, bareQ, fringeP, fringeQ, ju, jw⟩ := T.tag3ClearD_spec M D₀ hW hF bg b e₀ slots
    empty helen ws pre dsx bsx hx rx hdsx adjx lastx dsy bsy hy ry hdsy adjy lasty
  have uw : u ≠ w := by
    intro e
    simp only [u, w, tag3ClearW] at e
    split_ifs at e <;> have := (sweepName_injective b e).1 <;> omega
  exact ⟨facts, ⟨stemP, stemQ, bareP, bareQ, fringeP, fringeQ, List.filter_sublist.subperm,
    T.bigonInterior_ports M D.m D.hostIn D.legs _ D.old D.root D.stem D.fringe D.rf facts.written facts.faces bg
      stemP stemQ bareP bareQ fringeP fringeQ ju jw uw⟩, bigonInterior_attached D.old u w⟩

end ReplayTable

end SymPlGH.Record.Direct
