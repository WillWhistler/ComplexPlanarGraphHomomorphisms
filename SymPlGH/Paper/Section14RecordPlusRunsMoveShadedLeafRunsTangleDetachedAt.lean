module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleDetached
public import SymPlGH.Paper.Section14RecordPlusRunsFormBaseVector

/-!
# The expansion of a detached node of a record is a tangle (Lemma 14.40, Lemma 14.22)

At a detached node of the expressions of a record the expansion with markers has the shape `detShapeE`
(`plusAt_detached_eq`): the inclusion of the wire `m` of the detached tree into the two colours of its side, the map of
the tree below the equality tensor of one leg, the colour crossing the string `Y` of the items of the tree, the
equality tensor of two legs and the identity on `Y`. It is a tangle (`tangle_detachedAt`): the letters of the wire go
to markers, and the places of `Y` are paired as the map of the tree pairs them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section At

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- **The expansion with markers of a detached node.** -/
theorem plusAt_detached_eq {j w : ℕ} {t : RTree} (he : R.exprs[j]? = some (.detached t w))
    {X : CExpr P.R.signature} (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X) :
    ∃ m kI kO kW l, ∃ tm : CExpr P.R.signature × ℕ, (K.detached t R.program w).src = [m] ∧
      Cat.inclusion (Cat.side m) m = some kI ∧ Cat.eqOne (Cat.side m) = some kO ∧
      Cat.treeMap R.program (Cat.legTag R.program) j (Cat.side m) t 2 = some tm ∧
      Cat.eqTwo (Cat.side m) = some kW ∧ t.items = some l ∧
      X = detShapeE (Cat.wrapOcc R.program (Cat.legTag R.program j 0) kI (Cat.wl m)
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
        (Cat.wrapOcc R.program (Cat.legTag R.program j 1) kO [] [Cat.colourLetter (Cat.side m) false]) tm.1
        (Cat.wrapOcc R.program (Cat.legTag R.program j tm.2) kW
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])
        (Cat.crossLeft R.program (Cat.side m) false (Cat.ports R.program (dualItems l)))
        (Cat.idPorts R.program (Cat.ports R.program (dualItems l)))
        (Cat.colourPort R.program (Cat.side m) true) (Cat.colourPort R.program (Cat.side m) false) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej] at hX
  simp only [PlusCatalogue.nodePlus] at hX
  split at hX
  · rename_i m hm
    simp only [PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hX
    obtain ⟨incl, ⟨kI, hkI, rfl⟩, one, ⟨kO, hkO, rfl⟩, tm, htm, two, ⟨kW, hkW, rfl⟩, l, hl, rfl⟩ := hX
    exact ⟨m, kI, kO, kW, l, tm, hm, hkI, hkO, htm, hkW, hl, rfl⟩
  · cases hX

/-- **A local tensor with its markers, all of whose places go to markers.** -/
theorem wrapOcc_ends (ws : WordProgram) (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (hin : (P.R.signature.input k).length = u.length) (hout : (P.R.signature.output k).length = v.length) (o : ℕ) :
    ∃ π, Tangle (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o π ∧
      (runSrc (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o).length = u.length ∧
      (runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o).length = v.length ∧
      (∀ a, ∃ x, π (.s a) = .e x) ∧ ∀ b, ∃ x, π (.t b) = .e x := by
  obtain ⟨h1, h2⟩ := wrapOcc_lengths (Cat := Cat) (ws := ws) i j k u v hu hv o
  exact ⟨_, tangle_wrapOcc Cat ws i j k u v hu hv hin hout o, h1, h2, fun a => ⟨_, rfl⟩, fun b => ⟨_, rfl⟩⟩

/-- **The expansion with markers of a detached node is a tangle**: the letters of its wire go to markers, and the places
of the string of the tree are paired as the map of the tree pairs them. -/
theorem tangle_detachedAt {j w : ℕ} {t : RTree} {m0 : Letter} (he : R.exprs[j]? = some (.detached t w))
    {X : CExpr P.R.signature} (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X)
    (hsrc : (K.detached t R.program w).src = [m0]) (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side m0) t)
    (hports : ∀ l, t.items = some l → ∀ q ∈ Cat.ports R.program (dualItems l), q.1 < Cat.n1 R.program)
    (hlen : ∀ l, t.items = some l →
      mapTreeLen Cat R.program t = portsLenT (Cat.plusProgram R.program) (Cat.ports R.program (dualItems l)))
    (o : ℕ) :
    ∃ π, Tangle (Cat.plusProgram R.program) X o π ∧
      (runSrc (Cat.plusProgram R.program) X o).length = (Cat.wl m0).length ∧
      (runTgt (Cat.plusProgram R.program) X o).length = mapTreeLen Cat R.program t ∧
      (∀ i, i < (Cat.wl m0).length → ∃ x, π (.s i) = .e x) ∧
      ∀ k, k < mapTreeLen Cat R.program t → (match mapTreePart Cat R.program t k with
        | some k' => π (.t k) = .t k'
        | none => ∃ x, π (.t k) = .e x) := by
  obtain ⟨m, kI, kO, kW, l, tm, hm, hkI, hkO, htm, hkW, hl, rfl⟩ := plusAt_detached_eq (Cat := Cat) he hX
  rw [hsrc] at hm
  cases hm
  set ws := R.program
  set s := Cat.side m0
  set Y := Cat.ports ws (dualItems l)
  have hcT := colourPort_length (Cat := Cat) (ws := ws) (hcol true)
  have hcF := colourPort_length (Cat := Cat) (ws := ws) (hcol false)
  have hwl : ∀ a ∈ Cat.wl m0, a ∈ Cat.letters := Cat.wl_listed m0
  have hc2 : ∀ a ∈ [Cat.colourLetter s true, Cat.colourLetter s false], a ∈ Cat.letters := by
    simp [hcol true, hcol false]
  have hc1 : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [hcol false]
  have hnil : ∀ a ∈ ([] : Word), a ∈ Cat.letters := by simp
  have hIw := Cat.inclusion_words s m0 kI hkI
  have hOw := Cat.eqOne_words s kO hkO
  have hWw := Cat.eqTwo_words s kW hkW
  have hL := hlen l hl
  refine tangle_detShape (ws := Cat.plusProgram ws) _ _ _ _ _ _ _ _ o (Cat.wl m0).length (mapTreeLen Cat ws t)
    (mapTreePart Cat ws t) hcT hcF ?_ ?_ ?_ ?_ ?_ ?_
  · intro o'
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := wrapOcc_ends (Cat := Cat) ws j 0 kI _ _ hwl hc2
      (by rw [hIw.1]; simp) (by rw [hIw.2]; rfl) o'
    exact ⟨π, h1, h2, h3, fun i _ => h4 i, h5 0, h5 1⟩
  · intro o'
    obtain ⟨π, h1, h2, h3, -, h5⟩ := wrapOcc_ends (Cat := Cat) ws j 1 kO [] _ hnil hc1
      (by rw [hOw.1]; rfl) (by rw [hOw.2]; rfl) o'
    exact ⟨π, h1, h2, h3, h5 0⟩
  · intro o'
    exact mapSpec_treeMap j s hcol t 2 tm.1 tm.2 htm hok o'
  · intro o'
    obtain ⟨π, h1, h2, h3, h4, -⟩ := wrapOcc_ends (Cat := Cat) ws j tm.2 kW _ [] hc2 hnil
      (by rw [hWw.1]; rfl) (by rw [hWw.2]; rfl) o'
    exact ⟨π, h1, h2, h3, h4 0, h4 1⟩
  · intro o'
    obtain ⟨π, h1, h2, h3, -, h5, h6⟩ := tangle_crossLeft (Cat := Cat) (ws := ws) (hcol false) Y o' (hports l hl)
    rw [← hL] at h2 h3 h5 h6
    exact ⟨π, h1, h2, h3, h5, h6⟩
  · intro o'
    obtain ⟨π, h1, h2, h3, -, h4⟩ := tangle_idPorts (Cat := Cat) (ws := ws) o' Y
    rw [← hL] at h2 h3 h4
    exact ⟨π, h1, h2, h3, h4⟩

end At

end SymPlGH.Paper.Section14Record
