module

public import SymPlGH.Paper.Section14PlusWrapKeys

/-! Computing the occurrence lists of rotations and maps of rotated forms. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run idxsProgram idxsProgram_run takeP takeP_run)
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run addP addP_run getDP getDP_run
  singleProgram singleProgram_run isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)

variable {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}

/-- Each item in a rotation and each port in a map of a rotated form
gives one wrap. Its cup occurs at twice its index past the initial leaf. -/
def rotationBandsP (pre : Program I (List Step) eI stepsBits)
    (markers : Program I (List A) eI (listBitEncoding eA))
    (ps : Program I (List (ℕ × Bool)) eI RB) (o : Program I ℕ eI NB) :
    Program I (List (List Step × OccKey)) eI geomKeysBits :=
  let t := entProgram (I := I) (eI := eI) NB
  let p := appP (inProgram pre) (p36WrapStepsP (takeP t (inProgram markers)))
  let addr := addP (inProgram o) (addP t t)
  let port := getDP t (inProgram ps) (0,false)
  mapWithProgram ((idxsProgram eA).comp markers) (p.fanout (bendOwnP.comp (addr.fanout port)))

theorem rotationBandsP_run (pre : Program I (List Step) eI stepsBits)
    (markers : Program I (List A) eI (listBitEncoding eA))
    (ps : Program I (List (ℕ × Bool)) eI RB) (o : Program I ℕ eI NB) (x : I) :
    (rotationBandsP pre markers ps o).run x =
      (List.range (markers.run x).length).map fun j =>
        (pre.run x ++ p36WrapSteps j, ownKey ((ps.run x).getD j (0,false)) (o.run x + 2*j)) := by
  simp only [rotationBandsP, mapWithProgram_run, idxsProgram_run, Program.comp_run,
    Program.fanout_run, appP_run, addP_run, p36WrapStepsP_run, takeP_run, getDP_run,
    inProgram_run, entProgram_run, two_mul, List.length_take]
  apply List.map_congr_left
  intro j hj
  rw [Nat.min_eq_left (List.mem_range.mp hj).le]
  exact congrArg (Prod.mk _) (bendOwnP_run _ _ _)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) (ws : Program I WordProgram eI programBits)
    (items : Program I (List Item) eI ItemsB) (o : Program I ℕ eI NB)

/-- The projected keys at a rotation. -/
def rotateKeysP : Program I (List (List Step × OccKey)) eI geomKeysBits :=
  rotationBandsP (constant _ stepsBits [Step.compL]) items (dualPortsP (portsP CP ws items)) o

theorem rotateKeysP_run (x : I) :
    (rotateKeysP CP ws items o).run x = geomKeys (rotateE Cat (ws.run x) (items.run x) (o.run x)) := by
  simp only [rotateKeysP, rotationBandsP_run, dualPortsP_run, portsProgram_run, constant_run,
    geomKeys, rotateE, List.map_map]
  rfl

/-- A rotated map keeps a port for the empty word if the list has no ports. -/
def geomRotPortsP : Program I (List (ℕ × Bool)) eI RB :=
  let l := dualPortsP (portsP CP ws items)
  ifProgram (isNatProgram (lengthProgram l) 0)
    (singleProgram ((emptyAddrP CP ws).fanout (constant _ BB false))) l

theorem geomRotPortsP_run (x : I) :
    (geomRotPortsP CP ws items).run x = rotPorts Cat (ws.run x) (items.run x) := by
  simp only [geomRotPortsP, rotPorts, ifProgram_run, isNatProgram_run, lengthProgram_run,
    dualPortsP_run, portsProgram_run, singleProgram_run, Program.fanout_run, emptyAddrP_run,
    constant_run]
  cases dualPorts (Cat.ports (ws.run x) (items.run x)) <;> simp

def geomInclPreP (f : Program I Bool eI BB) : Program I (List Step) eI stepsBits :=
  ifProgram f (constant _ stepsBits [Step.compR, Step.tens_l]) (constant _ stepsBits [])

theorem geomInclPreP_run (f : Program I Bool eI BB) (x : I) (v : Option A)
    (hf : f.run x = v.isSome) : (geomInclPreP f).run x = inclPre v := by
  rw [geomInclPreP, ifProgram_run, hf]
  cases v <;> simp [inclPre]

variable (right left : Program I Bool eI BB)
  (inner : Program I (List (List Step × OccKey)) eI geomKeysBits)

/-- Only the two inclusion flags of the sides are needed for these keys. -/
def rotMapKeysP : Program I (List (List Step × OccKey)) eI geomKeysBits :=
  let ps := geomRotPortsP CP ws items
  let r := geomInclPreP right
  let l := geomInclPreP left
  let start := appP (appP (constant eI stepsBits [Step.compL]) r) l
  let p := appP (appP (appP start (p36WrapStepsP ps)) l) r
  appP (rotationBandsP start ps ps o) (prefKeysP p inner)

theorem rotMapKeysP_run (x : I) {α β : Type} (oR : Option α) (oL : Option β)
    (es : List GeomEntry) (hr : right.run x = oR.isSome) (hl : left.run x = oL.isSome)
    (hin : inner.run x = geomKeys es) :
    (rotMapKeysP CP ws items o right left inner).run x =
      geomKeys (rotMapE Cat (ws.run x) oR oL (items.run x) (o.run x) es) := by
  simp only [rotMapKeysP, appP_run, rotationBandsP_run, prefKeysP_run_geom _ inner x es hin,
    p36WrapStepsP_run, geomRotPortsP_run, geomInclPreP_run _ x _ hr,
    geomInclPreP_run _ x _ hl, constant_run]
  simp only [geomKeys, rotMapE, prefE, List.map_append, List.map_map]
  rfl

end SymPlGH.Paper.Section14Composite
