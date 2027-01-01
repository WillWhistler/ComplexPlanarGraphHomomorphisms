module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleStatement

/-!
# Reading a component in the nested list encoding

A polynomial-time program that rewrites the bits of a component from the
framed encoding of its producer to the nested list encoding used by the list
programs: the vertex count stays unary, every list becomes a framed list.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The nested list encoding of a component. -/
abbrev localComponentBits : BitEncoding RawComponent :=
  prodBitEncoding unaryNatBitEncoding
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))))

open PlanarHom.Complexity in
/-- Binary naturals: the same words. -/
noncomputable def natRecode : Program ℕ ℕ PlanarHom.Complexity.BitEncoding.nat.toFinEncoding
    natBitEncoding :=
  (fp_id PlanarHom.Complexity.BitEncoding.nat).toLocalProgram natBitEncoding (fun _ => rfl)

open PlanarHom.Complexity in
/-- Bits: the same words. -/
noncomputable def boolRecode : Program Bool Bool PlanarHom.Complexity.BitEncoding.bool.toFinEncoding
    boolBitEncoding :=
  (fp_id PlanarHom.Complexity.BitEncoding.bool).toLocalProgram boolBitEncoding (fun _ => rfl)

open PlanarHom.Complexity in
/-- Unary naturals. -/
noncomputable def unaryRecode :
    Program ℕ ℕ PlanarHom.Complexity.BitEncoding.unaryNat.toFinEncoding unaryNatBitEncoding :=
  PlanarHom.LocalUnaryRecode.fp_recode.toLocalProgram unaryNatBitEncoding (fun _ => rfl)

open PlanarHom.Complexity in
/-- Pairs. -/
noncomputable def prodRecode {α β : Type} (ea : PlanarHom.Complexity.BitEncoding α)
    (eb : PlanarHom.Complexity.BitEncoding β) :
    Program (α × β) (α × β) (ea.prod eb).toFinEncoding
        (prodBitEncoding ea.toFinEncoding eb.toFinEncoding) :=
  (PlanarHom.LocalProductRecode.fp_recode ea eb).toLocalProgram _ (fun _ => rfl)

/-- Edges. -/
noncomputable def edgeRecode :
    Program (ℕ × ℕ) (ℕ × ℕ)
      (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).toFinEncoding
      (prodBitEncoding natBitEncoding natBitEncoding) :=
  (natRecode.parallel natRecode).comp (prodRecode _ _)

/-- Darts. -/
noncomputable def dartRecode :
    Program (ℕ × Bool) (ℕ × Bool)
      (PlanarHom.Complexity.BitEncoding.nat.prod
          PlanarHom.Complexity.BitEncoding.bool).toFinEncoding
      (prodBitEncoding natBitEncoding boolBitEncoding) :=
  (natRecode.parallel boolRecode).comp (prodRecode _ _)

/-- Edge lists. -/
noncomputable def edgesRecode :
    Program (List (ℕ × ℕ)) (List (ℕ × ℕ))
      (PlanarHom.Complexity.BitEncoding.nat.prod
          PlanarHom.Complexity.BitEncoding.nat).list.toFinEncoding
      (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) :=
  (mapFramedList edgeRecode).comp (PlanarHom.LocalListRecode.localProgram _)

/-- Rotation rows. -/
noncomputable def rowsRecode :
    Program (List (List (ℕ × Bool))) (List (List (ℕ × Bool)))
      (PlanarHom.Complexity.BitEncoding.nat.prod
          PlanarHom.Complexity.BitEncoding.bool).list.list.toFinEncoding
      (listBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))) :=
  (mapFramedList ((mapFramedList dartRecode).comp (PlanarHom.LocalListRecode.localProgram _))).comp
    (PlanarHom.LocalListRecode.localProgram _)

/-- **Recoding a component** into the nested list encoding. -/
noncomputable def componentRecode :
    Program RawComponent RawComponent rawComponentBits.toFinEncoding localComponentBits :=
  (unaryRecode.parallel ((edgesRecode.parallel rowsRecode).comp (prodRecode _ _))).comp
      (prodRecode _ _)

theorem natRecode_run (n : ℕ) : natRecode.run n = n :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ n

theorem boolRecode_run (b : Bool) : boolRecode.run b = b :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ b

theorem unaryRecode_run (n : ℕ) : unaryRecode.run n = n :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ n

theorem prodRecode_run {α β : Type} (ea : PlanarHom.Complexity.BitEncoding α)
    (eb : PlanarHom.Complexity.BitEncoding β) (p : α × β) : (prodRecode ea eb).run p = p :=
  PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ p

theorem listRecode_run {α : Type} (e : PlanarHom.Complexity.BitEncoding α) (xs : List α) :
    (PlanarHom.LocalListRecode.localProgram e).run xs = xs := rfl

theorem componentRecode_run (x : RawComponent) : componentRecode.run x = x := by
  obtain ⟨n, edges, rows⟩ := x
  have he : edgeRecode.run = id := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [edgeRecode, Program.comp_run, prodRecode_run, Program.parallel_run, natRecode_run,
        id]
  have hd : dartRecode.run = id := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [dartRecode, Program.comp_run, prodRecode_run, Program.parallel_run, natRecode_run,
      boolRecode_run, id]
  have hr : ((mapFramedList dartRecode).comp (PlanarHom.LocalListRecode.localProgram
      (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.bool))).run =
          id := by
    funext l
    simp only [Program.comp_run, listRecode_run, mapFramedList_run, hd, List.map_id, id]
  simp only [componentRecode, Program.comp_run, Program.parallel_run, prodRecode_run,
      unaryRecode_run,
    edgesRecode, rowsRecode, mapFramedList_run, listRecode_run, he, hr, List.map_id]

end SymPlGH.Paper.Witnesses
