module

public import SymPlGH.Paper.Section14RecordMoveShaded

/-!
# The naming after the shaded bigon (proof of Lemma 14.23)

The record after the shaded bigon names its legs by `sbNaming`, from the naming `nm` of the record before and the new
legs of the move in the open state (`zpx zpy zLx zLy` of the plan of the black bigon):

* a crossing on the path of a re-rooted tree, under the key `b + key`, reads the exchanged sides of `key`
  (`rerootNaming`);
* the crossing of the graft at `P_x` (key `2b`) reads the old legs `zI` of `I` on its near side and `zpx` reversed on
  its far side;
* the crossing of the `j`-th tree of the left side in the graft at `Q_y` (key `2b + 1 + j`) reads the legs of that
  tree in `zs = legs(J) ++ zpy` on its near side and its legs in `zLy`, reversed, on its far side;
* a tree of the left side, now in the graft at `P_x`, reads its legs renamed to `zLx`; a tree of the right side of
  `I`, now in the graft at `Q_y`, reads its legs renamed to `zpy` (`sbRename`); every other leg keeps its name;
* the crossings and readout leaves written by the normal form read as `normNaming` of its steps says.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The legs of the hanging trees of a stretch, read through a naming. -/
def stretchLegs (ws : WordProgram) (nm : Naming) (fs : List (Bool × RTree)) : List ℕ :=
  fs.flatMap fun f => (f.2.toCTree ws nm).legs

/-- **The renaming of the legs of the moved trees**: the legs of the trees of the left side of `J I` to `zLx`, the
legs of `I` to `zpy`, every other leg kept. -/
def sbRename (ws : WordProgram) (nm : Naming) (J I : List (Bool × RTree)) (zpy zLx : List ℕ) (n : ℕ) : ℕ :=
  if n ∈ stretchLegs ws nm ((J ++ I).filter fun f => !f.1) then
    renameTo (stretchLegs ws nm ((J ++ I).filter fun f => !f.1)) zLx n
  else renameTo (stretchLegs ws nm I) zpy n

/-- The legs of the `j`-th tree of the left side of a stretch in a list of legs aligned with the legs of all its
trees: the chunk of `zs` at the place of that tree. -/
def leftChunk (ws : WordProgram) (nm : Naming) : List (Bool × RTree) → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | f :: fs, zs, j =>
    if f.1 then leftChunk ws nm fs (zs.drop (f.2.toCTree ws nm).legs.length) j
    else if j = 0 then zs.take (f.2.toCTree ws nm).legs.length
    else leftChunk ws nm fs (zs.drop (f.2.toCTree ws nm).legs.length) (j - 1)

/-- The legs of the `j`-th tree of the left side in a list aligned with the legs of the trees of the left side. -/
def leftChunkL (ws : WordProgram) (nm : Naming) : List (Bool × RTree) → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | f :: fs, zLs, j =>
    if f.1 then leftChunkL ws nm fs zLs j
    else if j = 0 then zLs.take (f.2.toCTree ws nm).legs.length
    else leftChunkL ws nm fs (zLs.drop (f.2.toCTree ws nm).legs.length) (j - 1)

/-- **The naming of the trees before the normal form** after the shaded bigon. -/
def sbNaming₀ (r : Record) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ) : Naming := fun κ s i =>
  let b := r.sbKeyBound
  let pt := r.sbParts d
  let zs := stretchLegs r.program nm pt.J ++ zpy
  if κ = 2 * b then
    (if s = nearSide then (stretchLegs r.program nm pt.I).getD i 0
      else if s = farSide then zpx.reverse.getD i 0 else 0)
  else if 2 * b < κ ∧ κ < 2 * b + 1 + pt.sL.1.length then
    (if s = nearSide then (leftChunk r.program nm (pt.J ++ pt.I) zs (κ - (2 * b + 1))).getD i 0
      else if s = farSide then (leftChunkL r.program nm (pt.J ++ pt.I) zLy (κ - (2 * b + 1))).reverse.getD i 0
      else 0)
  else sbRename r.program nm pt.J pt.I zpy zLx (rerootNaming nm b κ s i)

/-- **The naming after the shaded bigon**: that of the trees before the normal form, read through its steps. -/
def sbNaming (r : Record) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ) : Naming :=
  normNaming (r.sbParts d).steps (sbNaming₀ r d nm zpx zpy zLx zLy)

end SymPlGH.Paper.Section14Record
