module

public import SymPlGH.Paper.Section14PlusWrapCrossing
public import SymPlGH.Paper.Section14PlusWrapIntervals
public import SymPlGH.Paper.Section14PlusDiscTextGeometry

/-!
# Occurrences of nonempty blocks inserted in the front of a disc

The position calculation for cup insertions supplies either an inherited
entry or the index of a new block. The same index in the occurrence list
determines its ribbon, sign and offset in the original compressed cup.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- The exact list of cut positions used by `cupBlocks`. -/
abbrev p36InsertCuts (Cat : PlusCatalogue P) (r : Record) (i : ℕ) (G : List ℕ) : List ℕ :=
  wrapCuts (Cat.flatW (r.program.word i)).length 0
    (G ++ G.map ((Cat.flatW (r.program.word i)).length + ·))

/-- Information attached to a new entry, including the chosen index and the
original compressed cup occurrence after decoding the slot path. -/
def P36Inserted (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (o i : ℕ) (cuts : List ℕ)
    (X : Word) (k : ℕ × Occ) : Prop :=
  let rs := refsCut Cat r.program (i+1) i false cuts
  let D := Record.ribbonDiagram Cat K r
  ∃ (j : ℕ) (q : ℕ × Bool), rs[j]? = some q ∧
    (wrapRefs Cat r o i false cuts)[j]? = some (q, k.2) ∧
    k.1 = Cat.flatAddr r.program q.1 ∧ q.1 < r.program.length ∧ X = oflat Cat r.program q.1 q.2 ∧
    k.1 < D.nNodes ∧ k.2 ∈ D.path k.1 ∧
    k.2.2 = encB ⟨o, 0, 0, false⟩ ∧ k.2.1.length ≤ 2 * (i+1) ∧
    Record.occOf Cat K r k.2 =
      ⟨o, 0, ((rs.take j).map fun z => (oflat Cat r.program z.1 z.2).length).sum, q.2⟩ ∧
    X = portWordAt (Record.tws Cat K r) (k.1, q.2)

/-- For the key of a placed cup, `getD` actually finds the occurrence at the
same index as the chosen block. No positivity is required of earlier blocks. -/
theorem p36_insert_block (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    {i o : ℕ} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, false)) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (G : List ℕ) {j : ℕ} {X : Word} (hx : (cupBlocks Cat r.program i G)[j]? = some X)
    (hne : X ≠ []) :
    let cuts := p36InsertCuts Cat r i G
    let z := (wrapRefs Cat r o i false cuts).getD j ((0, false), ([], 0))
    P36Inserted Cat K r o i cuts X (Cat.flatAddr r.program z.1.1, z.2) := by
  let cuts := p36InsertCuts Cat r i G
  rw [cupBlocks, List.getElem?_map] at hx
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨a, hz, hlo, hp, hcode, hlen, _, _, _, hw⟩ :=
    wrapRefs_get wl hf ha hb htr hcov hc hinv hflat hi hcup cuts hq hne
  have hqi := p36_refsCut_bound Cat r.program hb (i+1) i false cuts hi q (List.mem_of_getElem? hq)
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hz
  dsimp only
  rw [List.getD_eq_getElem _ _ hj, he]
  exact ⟨j, q, hq, hz, rfl, hqi, rfl, hlo, hp, hcode, hlen, wrapRefs_offset wl hf ha hb hi hz, hw⟩

section Insert
variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    {i o : ℕ} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, false)) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (G : List ℕ) (kf : ℕ → ℕ × Occ)
    (hk : ∀ j, kf j = (let z := (wrapRefs Cat r o i false (p36InsertCuts Cat r i G)).getD j ((0, false), ([], 0))
                       (Cat.flatAddr r.program z.1.1, z.2)))
include hf ha hb htr hcov hc hinv hflat hi hcup hk

/-- An entry of a nonempty string after insertion inherits a key or records a
block occurrence in the original cup. The key condition holds by definition
for the key of a block. -/
theorem p36_insertCups_keys {d : Disc Letter (Piece P)} {n : ℕ} {es : List (List Step × Word × (ℕ × Occ))}
    {x : List Step × Word × (ℕ × Occ)}
    (he : x ∈ insCupsE (plusKinds Cat r.program) d n (cupBlocks Cat r.program i G) kf es)
    (hne : x.2.1 ≠ []) :
    (∃ y ∈ es, x.2 = y.2) ∨ P36Inserted Cat K r o i (p36InsertCuts Cat r i G) x.2.1 x.2.2 := by
  rcases insCupsE_keys (K := plusKinds Cat r.program) d n _ kf es x he with hold | ⟨j,hj,hx⟩
  · exact .inl hold
  · right
    rw [hx, hk]
    rw [hx] at hne
    exact p36_insert_block wl hf ha hb htr hcov hc hinv hflat hi hcup G (List.getElem?_eq_getElem hj) hne

/-- A nonempty wrap or bend of the pruned family after cup placement has an
entry at the same path, with either an old key or a certified new occurrence. -/
theorem p36_insertCups_lookup {d : Disc Letter (Piece P)} {n : ℕ} {es : List (List Step × Word × (ℕ × Occ))}
    (hold : FamCovered d.family es) (leaf : Disc Letter (Piece P) → Bool)
    {δ : Disc Letter (Piece P)} {t : List Step} {X : Word}
    (he : (δ,t) ∈ discPrunedFamily leaf (d.insertCups (plusKinds Cat r.program) n (cupBlocks Cat r.program i G)))
    (hs : δ.str = some X) (hne : X ≠ []) :
    ∃ k, (t,X,k) ∈ insCupsE (plusKinds Cat r.program) d n (cupBlocks Cat r.program i G) kf es ∧
       ((∃ y ∈ es, (X,k) = y.2) ∨ P36Inserted Cat K r o i (p36InsertCuts Cat r i G) X k) := by
  have h := famCovered_insertCups (K := plusKinds Cat r.program) d n (cupBlocks Cat r.program i G) kf es hold
  obtain ⟨k,hk'⟩ := h (δ,t) (mem_family_of_mem_discPruned leaf _ _ he) X hs
  exact ⟨k,hk',p36_insertCups_keys wl hf ha hb htr hcov hc hinv hflat hi hcup G kf hk hk' hne⟩
end Insert

end SymPlGH.Paper.Section14Composite
