module

public import SymPlGH.Paper.Section14PlusDiscFamilyCand
public import SymPlGH.Paper.Section14PlusDiscFamilyChildArr

/-! Reading the child positions of a C1 row from its bounded arrangement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
  SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run appP appP_run)

variable {n N Dn : ℕ} {P : PlusData} {I : Type} {eI : BitEncoding I}
    {eA : BitEncoding (ArrBItems n N Dn)}
    (entryP : Program I (DiscEntry P) eI (discEntryBits P))
    (aP : Program I (ArrBItems n N Dn) eI eA)

/-- A local tensor adds a composition step to each arm. -/
def rawC1Arms (s : Bool × ArrBItems n N Dn) : List (List Step) :=
  match s.2 with
  | none => []
  | some l => (childArmPaths (l.1.map Subtype.val)).map fun q => if s.1 then Step.compR :: q else q

/-- Construct the absolute child positions from the tag and position of the
actual entry and the bounded item list returned by the arrangement program. -/
def rawC1PathsP : Program I (List (List Step)) eI (listBitEncoding stepsBits) :=
  let tag := (projectFirst NB _).comp entryP
  let pos := (projectFirst stepsBits _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp entryP))
  let arms := (ofFiniteDomain (prodBitEncoding BB eA) (listBitEncoding stepsBits) rawC1Arms).comp
    ((isNatProgram tag 1).fanout aP)
  mapWithProgram arms (appP (inProgram pos) (entProgram stepsBits))

theorem rawC1PathsP_run (y : I) :
    (rawC1PathsP entryP aP).run y =
      (rawC1Arms (decide ((entryP.run y).1 = 1), aP.run y)).map
        (fun q => (entryP.run y).2.2.1 ++ q) := by
  simp only [rawC1PathsP, mapWithProgram_run, Program.comp_run, ofFiniteDomain_run,
    Program.fanout_run, isNatProgram_run, appP_run, inProgram_run, entProgram_run, projectFirst_run,
    projectSecond_run]
  rfl

theorem rawC1PathsP_local (y : I) (keys : List (List Step × WrapKey)) (p : Word)
    (lam : Option (Term Letter (Section14Composite.Piece P))) (body : Body Letter (Section14Composite.Piece P)) (pos : List Step)
    (he : entryP.run y = discEntryOf keys (.local p lam body, pos))
    (l : List (ArrItem n)) (ha : aP.run y = itemsClip l)
    (hb : ∀ i ∈ l, i.Bnd N) (hl : l.length ≤ Dn) :
    (rawC1PathsP entryP aP).run y =
      (childArmPaths l).map fun q => pos ++ (if lam.isSome then Step.compR :: q else q) := by
  obtain ⟨L,hL⟩ := itemsClip_isSome l hb hl
  rw [rawC1PathsP_run, he, ha, hL]
  simp only [discEntryOf, rawC1Arms, itemsClip_eq_some hL, List.map_map, Function.comp_def]
  cases lam <;> rfl

theorem rawC1PathsP_slot (y : I) (keys : List (List Step × WrapKey)) (p : Word)
    (lam : Option (Term Letter (Section14Composite.Piece P))) (body : Body Letter (Section14Composite.Piece P)) (pos : List Step)
    (he : entryP.run y = discEntryOf keys (.local p lam body, pos))
    (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n) (S : CouponSignature n)
    (ha : aP.run y = itemsClip (arrBodyItems Cat ws lo body))
    (hb : ∀ i ∈ arrBodyItems Cat ws lo body, i.Bnd N)
    (hl : (arrBodyItems Cat ws lo body).length ≤ Dn)
    (j : Fin (decodeArr S (arrBodyItems Cat ws lo body) [[]]).2.2.holes) :
    ((rawC1PathsP entryP aP).run y)[j.val]? =
      some (pos ++ (if lam.isSome then Step.compR :: ((bodyDiscPaths body).getD j.val (.bend [], [])).2
        else ((bodyDiscPaths body).getD j.val (.bend [], [])).2)) := by
  rw [rawC1PathsP_local entryP aP y keys p lam body pos he _ ha hb hl, List.getElem?_map,
    (childArr_get Cat ws lo S body j).2]
  rfl

end SymPlGH.Paper.Section14Record
