module

public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.CrossStep
public import SymPlGH.Even.Direct.Leaf.LeafLaw

/-!
# Fringe leaves, host paths and the nodes of the writers, as programs

Lemma 14.8, Theorem 14.10 and Lemma 14.23: a corner pass moves the
fringe leaves of a host path, renames their old ribbons and writes the crossings of the path; the writers build strip,
corner, decoder, COPY and grouping junction nodes. A fringe leaf is encoded by its fields (`fLB`); the programs here
read and build fringe leaves, rename them (`renameLeafProgram`, a renaming of numbers read with the input being a program on
the pairs of a number and the input, `RenProgram`), move a host path (`shiftPathProgram`, in the closed form `shiftPath_eq`), read
its internal ribbons (`pathInternalProgram`, `pathInternal_eq`), its old ribbons and its crossings (`pathCrossingsProgram`, the
crossings of a leaf in the closed form `leafCrossings_eq`), and build the nodes of a leaf (`leafNodesProgram`) and the
grouping junctions (`bundleNodeProgram`, `unbundleNodeProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run appP appP_run
  singleProgram singleProgram_run consP consP_run notP notP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.ReplayTable (leafOld pathInternal leafCrossings pathCrossings)

/-! ## Closed forms -/

/-- The leaf at the position `k` of a host path of `n` leaves moved to start at `a` and end at `h`. -/
def shiftLeaf (a h n k : ℕ) (f : FringeLeaf) : FringeLeaf :=
  { f with hostIn := if k = 0 then a else f.hostIn, hostOut := if k + 1 = n then h else f.hostOut }

/-- **A moved host path, leaf by leaf**: the first leaf reads `a`, the last writes `h`. -/
theorem shiftPath_eq (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ), shiftPath a h fs = fs.mapIdx (shiftLeaf a h fs.length)
  | [], _ => rfl
  | [f], a => by simp [shiftPath, shiftLeaf]
  | f :: g :: rest, a => by
      rw [shiftPath, shiftPath_eq h (g :: rest) g.hostIn]
      simp only [List.mapIdx_cons, List.length_cons, List.cons.injEq]
      refine ⟨by simp [shiftLeaf], by simp [shiftLeaf], ?_⟩
      congr 1
      funext k f'
      simp [shiftLeaf]

/-- **The internal ribbons of a host path, leaf by leaf**: the host ribbon after every leaf but the last, and the legs
of its chain. -/
theorem pathInternal_eq : ∀ fs : List FringeLeaf, pathInternal fs =
    (fs.mapIdx fun k f => (if k + 1 = fs.length then [] else [f.hostOut]) ++ linkLegs f.leg f.links).flatten
  | [] => rfl
  | [f] => by simp [pathInternal]
  | f :: g :: rest => by
      rw [pathInternal, pathInternal_eq (g :: rest)]
      simp only [List.mapIdx_cons, List.length_cons, List.flatten_cons]
      have e : ∀ k : ℕ, (k + 1 + 1 = rest.length + 1 + 1) = (k + 1 = rest.length + 1) := fun k => by
        simp only [Nat.add_right_cancel_iff]
      simp only [e]
      simp

/-- Folding the crossing step over the links gives the reversed dual inputs, the start, and the
outputs. -/
theorem foldl_crossings (links : List StripLink) : ∀ acc : List (ℕ × Bool),
    links.foldl (fun ξ l => (l.1, true) :: (ξ ++ [(l.2.1, false)])) acc =
      (links.map fun l => (l.1, true)).reverse ++ acc ++ links.map fun l => (l.2.1, false) := by
  induction links with
  | nil => intro acc; simp
  | cons l ls ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp

/-- **The crossings of a fringe leaf**: the `Y` ribbons into the leaf in reverse order, read as duals, the input, then
the `Y` ribbons out of the leaf. -/
theorem leafCrossings_eq (input : ℕ) (links : List StripLink) :
    leafCrossings input links =
      (links.map fun l => (l.1, true)).reverse ++ (input, true) :: links.map fun l => (l.2.1, false) := by
  rw [leafCrossings, foldl_crossings]
  simp

/-! ## The encoding of a fringe leaf -/

/-- The fields of a fringe leaf: its shore, decoder, input, leg, links and host ribbons. -/
abbrev FringeTuple := Bool × ℕ × ℕ × ℕ × List StripLink × ℕ × ℕ

/-- The fields of a fringe leaf. -/
def fringeTuple (f : FringeLeaf) : FringeTuple := (f.shore, f.decoder, f.input, f.leg, f.links, f.hostIn, f.hostOut)

/-- The fringe leaf of its fields. -/
def fringeOfTuple (x : FringeTuple) : FringeLeaf :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

/-- The encoding of the fields of a fringe leaf. -/
abbrev fTB : BitEncoding FringeTuple :=
  prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding linksB
    (prodBitEncoding NB NB)))))

/-- **The encoding of a fringe leaf**, by its fields. -/
def fLB : BitEncoding FringeLeaf :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.BitEncoding.ofPartialInverse fTB fringeTuple (fun x => some (fringeOfTuple x))
    fun _ => rfl

/-- The encoding of the lists of fringe leaves. -/
abbrev fLsB : BitEncoding (List FringeLeaf) := listBitEncoding fLB

/-- The fields of a fringe leaf, read off its code. -/
def fringeTupleProgram : Program FringeLeaf FringeTuple fLB fTB :=
  Program.ofEncodedWord fTB (encodeAsBits fLB) fringeTuple fun _ => rfl

/-- Running the program `fringeTupleProgram` on `f` returns `fringeTuple f`. -/
@[simp] theorem fringeTupleProgram_run (f : FringeLeaf) : fringeTupleProgram.run f = fringeTuple f := rfl

/-- The code of a fringe leaf from its fields. -/
def fringeOfTupleProgram : Program FringeTuple FringeLeaf fTB fLB :=
  Program.ofEncodedWord fLB (encodeAsBits fTB) fringeOfTuple fun _ => rfl

/-- Running the program `fringeOfTupleProgram` on `x` returns `fringeOfTuple x`. -/
@[simp] theorem fringeOfTupleProgram_run (x : FringeTuple) : fringeOfTupleProgram.run x = fringeOfTuple x := rfl

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-! ## The fields of a fringe leaf -/

section Fields

variable (f : Program I FringeLeaf eI fLB)

/-- The fields of a fringe leaf of the input. -/
def leafFieldsProgram : Program I FringeTuple eI fTB := fringeTupleProgram.comp f

/-- The shore of a fringe leaf. -/
def leafShoreProgram : Program I Bool eI BB := (projectFirst BB _).comp (leafFieldsProgram f)

/-- The decoder of a fringe leaf. -/
def leafDecoderProgram : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond BB _).comp (leafFieldsProgram f))

/-- The decoder input of a fringe leaf. -/
def leafInputProgram : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (leafFieldsProgram f)))

/-- The leg of a fringe leaf. -/
def leafLegProgram : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    (leafFieldsProgram f))))

/-- The rest of the fields of a fringe leaf: its links and host ribbons. -/
def leafRestProgram : Program I (List StripLink × ℕ × ℕ) eI (prodBitEncoding linksB (prodBitEncoding NB NB)) :=
  (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    (leafFieldsProgram f))))

/-- The links of the chain of a fringe leaf. -/
def leafLinksProgram : Program I (List StripLink) eI linksB := (projectFirst linksB _).comp (leafRestProgram f)

/-- The host ribbon read by a fringe leaf. -/
def leafHostInProgram : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond linksB _).comp (leafRestProgram f))

/-- The host ribbon written by a fringe leaf. -/
def leafHostOutProgram : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond linksB _).comp (leafRestProgram f))

/-- Running the program `leafShoreProgram f` on `i` returns `(f.run i).shore`. -/
@[simp] theorem leafShoreProgram_run (i : I) : (leafShoreProgram f).run i = (f.run i).shore := rfl
/-- Running the program `leafDecoderProgram f` on `i` returns `(f.run i).decoder`. -/
@[simp] theorem leafDecoderProgram_run (i : I) : (leafDecoderProgram f).run i = (f.run i).decoder := rfl
/-- Running the program `leafInputProgram f` on `i` returns `(f.run i).input`. -/
@[simp] theorem leafInputProgram_run (i : I) : (leafInputProgram f).run i = (f.run i).input := rfl
/-- Running the program `leafLegProgram f` on `i` returns `(f.run i).leg`. -/
@[simp] theorem leafLegProgram_run (i : I) : (leafLegProgram f).run i = (f.run i).leg := rfl
/-- Running the program `leafLinksProgram f` on `i` returns `(f.run i).links`. -/
@[simp] theorem leafLinksProgram_run (i : I) : (leafLinksProgram f).run i = (f.run i).links := rfl
/-- Running the program `leafHostInProgram f` on `i` returns `(f.run i).hostIn`. -/
@[simp] theorem leafHostInProgram_run (i : I) : (leafHostInProgram f).run i = (f.run i).hostIn := rfl
/-- Running the program `leafHostOutProgram f` on `i` returns `(f.run i).hostOut`. -/
@[simp] theorem leafHostOutProgram_run (i : I) : (leafHostOutProgram f).run i = (f.run i).hostOut := rfl

end Fields

/-- A fringe leaf from its fields. -/
def mkLeafProgram (s : Program I Bool eI BB) (dec inp leg : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB)
    (hin hout : Program I ℕ eI NB) : Program I FringeLeaf eI fLB :=
  fringeOfTupleProgram.comp (s.fanout (dec.fanout (inp.fanout (leg.fanout (links.fanout (hin.fanout hout))))))

/-- Running the program `mkLeafProgram s dec inp leg links hin hout` on `i` returns `⟨s.run i, dec.run i,
inp.run i, leg.run i, links.run i, hin.run i, hout.run i⟩`. -/
@[simp] theorem mkLeafProgram_run (s : Program I Bool eI BB) (dec inp leg : Program I ℕ eI NB)
    (links : Program I (List StripLink) eI linksB) (hin hout : Program I ℕ eI NB) (i : I) :
    (mkLeafProgram s dec inp leg links hin hout).run i =
      ⟨s.run i, dec.run i, inp.run i, leg.run i, links.run i, hin.run i, hout.run i⟩ := rfl

/-! ## Renamings read with the input -/

/-- **A renaming of numbers read with the input**: a program on a number and the input. -/
abbrev RenProgram (I : Type) (eI : BitEncoding I) := Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB

/-- The renaming applied to a number of the input. -/
def renAtProgram (σ : RenProgram I eI) (x : Program I ℕ eI NB) : Program I ℕ eI NB := σ.comp (x.fanout (Program.identity eI))

/-- Running the program `renAtProgram σ x` on `i` returns `σ.run (x.run i, i)`. -/
@[simp] theorem renAtProgram_run (σ : RenProgram I eI) (x : Program I ℕ eI NB) (i : I) : (renAtProgram σ x).run i = σ.run (x.run i, i) :=
  rfl

/-- The renaming read in a map body. -/
def liftRenP {A : Type} {eA : BitEncoding A} (σ : RenProgram I eI) : RenProgram (A × I) (prodBitEncoding eA eI) :=
  σ.comp ((projectFirst NB _).fanout ((projectSecond eA eI).comp (projectSecond NB _)))

/-- Running the program `liftRenP σ` on `(e, (a, i))` returns `σ.run (e, i)`. -/
@[simp] theorem liftRenP_run {A : Type} {eA : BitEncoding A} (σ : RenProgram I eI) (e : ℕ) (a : A) (i : I) :
    (liftRenP (eA := eA) σ).run (e, (a, i)) = σ.run (e, i) := rfl

/-- **The renaming of the old ribbons of a corner pass** (`passName`): the slots from `j₀` of the step `kk`, in the
order of the list `olds`. -/
def passNameProgram (b kk j₀ : Program I ℕ eI NB) (olds : Program I (List ℕ) eI (listBitEncoding NB)) : RenProgram I eI :=
  sweepNameProgram (inProgram b) (inProgram kk) (addP (inProgram j₀) (idxOfProgram (entProgram NB) (inProgram olds)))

/-- Running the program `passNameProgram b kk j₀ olds` on `(e, i)` returns `passName (b.run i) (kk.run i)
(j₀.run i) (olds.run i) e`. -/
@[simp] theorem passNameProgram_run (b kk j₀ : Program I ℕ eI NB) (olds : Program I (List ℕ) eI (listBitEncoding NB)) (e : ℕ)
    (i : I) : (passNameProgram b kk j₀ olds).run (e, i) = passName (b.run i) (kk.run i) (j₀.run i) (olds.run i) e := by
  simp [passNameProgram, passName]

/-- The renaming of the `Y` ribbons of a link. -/
def renameLinkYP (σ : RenProgram I eI) : Program (StripLink × I) StripLink (prodBitEncoding LinkB eI) LinkB :=
  let l := entProgram (eI := eI) LinkB
  let y₁ := (projectFirst NB _).comp l
  let y₂ := (projectFirst NB _).comp ((projectSecond NB _).comp l)
  let rest := (projectSecond NB _).comp ((projectSecond NB _).comp l)
  (renAtProgram (liftRenP σ) y₁).fanout ((renAtProgram (liftRenP σ) y₂).fanout rest)

/-- Running the program `renameLinkYP σ` on `(l, i)` returns `(σ.run (l.1, i), σ.run (l.2.1, i),
l.2.2.1, l.2.2.2)`. -/
@[simp] theorem renameLinkYP_run (σ : RenProgram I eI) (l : StripLink) (i : I) :
    (renameLinkYP σ).run (l, i) = (σ.run (l.1, i), σ.run (l.2.1, i), l.2.2.1, l.2.2.2) := rfl

/-- **A fringe leaf with its old ribbons renamed** (`renameLeaf`). -/
def renameLeafProgram (σ : RenProgram I eI) (f : Program I FringeLeaf eI fLB) : Program I FringeLeaf eI fLB :=
  mkLeafProgram (leafShoreProgram f) (leafDecoderProgram f) (renAtProgram σ (leafInputProgram f)) (leafLegProgram f)
    (mapWithProgram (leafLinksProgram f) (renameLinkYP σ)) (leafHostInProgram f) (leafHostOutProgram f)

/-- Running the program `renameLeafProgram σ f` on `i` returns `renameLeaf (fun e => σ.run (e, i)) (f.run
i)`. -/
@[simp] theorem renameLeafProgram_run (σ : RenProgram I eI) (f : Program I FringeLeaf eI fLB) (i : I) :
    (renameLeafProgram σ f).run i = renameLeaf (fun e => σ.run (e, i)) (f.run i) := by
  simp only [renameLeafProgram, mkLeafProgram_run, leafShoreProgram_run, leafDecoderProgram_run, renAtProgram_run, leafInputProgram_run, leafLegProgram_run,
    mapWithProgram_run, leafLinksProgram_run, renameLinkYP_run, leafHostInProgram_run, leafHostOutProgram_run, renameLeaf]

/-! ## Host paths -/

/-- The fringe leaf of a map body over a list of leaves with their positions. -/
abbrev posLeafB : BitEncoding (ℕ × FringeLeaf) := prodBitEncoding NB fLB

/-- **A host path moved to start at `a` and end at `h`** (`shiftPath`). -/
def shiftPathProgram (a h : Program I ℕ eI NB) (fs : Program I (List FringeLeaf) eI fLsB) :
    Program I (List FringeLeaf) eI fLsB :=
  let k : Program ((ℕ × FringeLeaf) × I) ℕ (prodBitEncoding posLeafB eI) NB := (projectFirst NB fLB).comp (entProgram _)
  let f : Program ((ℕ × FringeLeaf) × I) FringeLeaf (prodBitEncoding posLeafB eI) fLB :=
    (projectSecond NB fLB).comp (entProgram _)
  mapWithProgram (enumProgram fs) (mkLeafProgram (leafShoreProgram f) (leafDecoderProgram f) (leafInputProgram f) (leafLegProgram f) (leafLinksProgram f)
    (ifProgram (eqP k (natProgram 0)) (inProgram a) (leafHostInProgram f))
    (ifProgram (eqP (addP k (natProgram 1)) (inProgram (lengthProgram fs))) (inProgram h) (leafHostOutProgram f)))

/-- Running the program `shiftPathProgram a h fs` on `i` returns `shiftPath (a.run i) (h.run i) (fs.run
i)`. -/
@[simp] theorem shiftPathProgram_run (a h : Program I ℕ eI NB) (fs : Program I (List FringeLeaf) eI fLsB) (i : I) :
    (shiftPathProgram a h fs).run i = shiftPath (a.run i) (h.run i) (fs.run i) := by
  rw [shiftPath_eq]
  simp only [shiftPathProgram, mapWithProgram_run, enumProgram_run, map_mapIdx_eq]
  congr 1
  funext k f
  simp [shiftLeaf]

/-- **The internal ribbons of a host path** (`pathInternal`). -/
def pathInternalProgram (fs : Program I (List FringeLeaf) eI fLsB) : Program I (List ℕ) eI (listBitEncoding NB) :=
  let k : Program ((ℕ × FringeLeaf) × I) ℕ (prodBitEncoding posLeafB eI) NB := (projectFirst NB fLB).comp (entProgram _)
  let f : Program ((ℕ × FringeLeaf) × I) FringeLeaf (prodBitEncoding posLeafB eI) fLB :=
    (projectSecond NB fLB).comp (entProgram _)
  flatMapWithProgram (enumProgram fs) (appP (ifProgram (eqP (addP k (natProgram 1)) (inProgram (lengthProgram fs))) (constant _ _ [])
    (singleProgram (leafHostOutProgram f))) (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f))))

/-- Running the program `pathInternalProgram fs` on `i` returns `pathInternal (fs.run i)`. -/
@[simp] theorem pathInternalProgram_run (fs : Program I (List FringeLeaf) eI fLsB) (i : I) :
    (pathInternalProgram fs).run i = pathInternal (fs.run i) := by
  rw [pathInternal_eq]
  simp only [pathInternalProgram, flatMapWithProgram_run, enumProgram_run, List.flatMap_def, map_mapIdx_eq]
  congr 2
  funext k f
  simp

/-- The old ribbons of a fringe leaf (`leafOld`). -/
def leafOldProgram (f : Program I FringeLeaf eI fLB) : Program I (List ℕ) eI (listBitEncoding NB) :=
  let y : Program StripLink (List ℕ) LinkB (listBitEncoding NB) :=
    consP (projectFirst NB _) (singleProgram ((projectFirst NB _).comp (projectSecond NB _)))
  consP (leafInputProgram f) (flattenProgram ((mapFramedList y).comp (leafLinksProgram f)))

/-- Running the program `leafOldProgram f` on `i` returns `leafOld (f.run i)`. -/
@[simp] theorem leafOldProgram_run (f : Program I FringeLeaf eI fLB) (i : I) : (leafOldProgram f).run i = leafOld (f.run i) := by
  simp [leafOldProgram, leafOld, List.flatMap_def]
  rfl

/-- **The old ribbons of a host path** (`(fs.flatMap leafOld)`). -/
def pathOldProgram (fs : Program I (List FringeLeaf) eI fLsB) : Program I (List ℕ) eI (listBitEncoding NB) :=
  flatMapWithProgram fs (leafOldProgram (entProgram fLB))

/-- Running the program `pathOldProgram fs` on `i` returns `(fs.run i).flatMap leafOld`. -/
@[simp] theorem pathOldProgram_run (fs : Program I (List FringeLeaf) eI fLsB) (i : I) :
    (pathOldProgram fs).run i = (fs.run i).flatMap leafOld := by
  simp [pathOldProgram]

/-- **The crossings of a fringe leaf** (`leafCrossings`). -/
def leafCrossingsProgram (f : Program I FringeLeaf eI fLB) : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB) :=
  let into : Program StripLink (ℕ × Bool) LinkB PortB := (projectFirst NB _).fanout (constant _ BB true)
  let out : Program StripLink (ℕ × Bool) LinkB PortB :=
    ((projectFirst NB _).comp (projectSecond NB _)).fanout (constant _ BB false)
  appP (revProgram ((mapFramedList into).comp (leafLinksProgram f)))
    (consP ((leafInputProgram f).fanout (constant _ BB true)) ((mapFramedList out).comp (leafLinksProgram f)))

/-- Running the program `leafCrossingsProgram f` on `i` returns `leafCrossings (f.run i).input (f.run
i).links`. -/
@[simp] theorem leafCrossingsProgram_run (f : Program I FringeLeaf eI fLB) (i : I) :
    (leafCrossingsProgram f).run i = leafCrossings (f.run i).input (f.run i).links := by
  rw [leafCrossings_eq]
  simp [leafCrossingsProgram]
  constructor

/-- **The crossings of a host path** (`pathCrossings`). -/
def pathCrossingsProgram (fs : Program I (List FringeLeaf) eI fLsB) :
    Program I (List (ℕ × Bool)) eI (listBitEncoding PortB) :=
  flatMapWithProgram fs (leafCrossingsProgram (entProgram fLB))

/-- Running the program `pathCrossingsProgram fs` on `i` returns `pathCrossings (fs.run i)`. -/
@[simp] theorem pathCrossingsProgram_run (fs : Program I (List FringeLeaf) eI fLsB) (i : I) :
    (pathCrossingsProgram fs).run i = pathCrossings (fs.run i) := by
  simp [pathCrossingsProgram, pathCrossings]

/-! ## Nodes -/

/-- A node with a label of the input. -/
def labelNodeProgram (label : Program I ℕ eI NB) (ports : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I MacroVertex eI VB :=
  ((sumInl NB exprBits).comp label).fanout ports

/-- Running the program `labelNodeProgram label ports` on `i` returns `(.inl (label.run i), ports.run i)`. -/
@[simp] theorem labelNodeProgram_run (label : Program I ℕ eI NB)
    (ports : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (labelNodeProgram label ports).run i = (.inl (label.run i), ports.run i) := rfl

/-- A node with a recipe of the input. -/
def recipeNodeProgram (recipe : Program I Expr eI exprBits) (ports : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I MacroVertex eI VB :=
  ((sumInr NB exprBits).comp recipe).fanout ports

/-- Running the program `recipeNodeProgram recipe ports` on `i` returns `(.inr (recipe.run i), ports.run
i)`. -/
@[simp] theorem recipeNodeProgram_run (recipe : Program I Expr eI exprBits)
    (ports : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (recipeNodeProgram recipe ports).run i = (.inr (recipe.run i), ports.run i) := rfl

/-- The recipe of a grouping junction (`junctionRecipe`). -/
def junctionRecipeProgram (e₀ w : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (exprIdProgram e₀) (exprIdProgram e₀)) (exprCupProgram w)

/-- Running the program `junctionRecipeProgram e₀ w` on `i` returns `junctionRecipe (e₀.run i) (w.run i)`. -/
@[simp] theorem junctionRecipeProgram_run (e₀ w : Program I ℕ eI NB) (i : I) :
    (junctionRecipeProgram e₀ w).run i = junctionRecipe (e₀.run i) (w.run i) := rfl

/-- The port reversed. -/
def flipPortProgram : Program (ℕ × Bool) (ℕ × Bool) PortB PortB := (projectFirst NB BB).fanout (notP (projectSecond NB BB))

/-- Running the program `flipPortProgram` on `p` returns `(p.1, !p.2)`. -/
@[simp] theorem flipPortProgram_run (p : ℕ × Bool) : flipPortProgram.run p = (p.1, !p.2) := rfl

/-- **The bundling junction** (`bundleNode`). -/
def bundleNodeProgram (e₀ w B : Program I ℕ eI NB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I MacroVertex eI VB :=
  recipeNodeProgram (junctionRecipeProgram e₀ w) (consP (portP B false) ((mapFramedList flipPortProgram).comp (revProgram ξ)))

/-- Running the program `bundleNodeProgram e₀ w B ξ` on `i` returns `bundleNode (e₀.run i) (w.run i)
(B.run i) (ξ.run i)`. -/
@[simp] theorem bundleNodeProgram_run (e₀ w B : Program I ℕ eI NB)
    (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (bundleNodeProgram e₀ w B ξ).run i = bundleNode (e₀.run i) (w.run i) (B.run i) (ξ.run i) := by
  simp [bundleNodeProgram, bundleNode]

/-- The port of a crossing renamed. -/
def renPortProgram (σ : RenProgram I eI) : Program ((ℕ × Bool) × I) (ℕ × Bool) (prodBitEncoding PortB eI) PortB :=
  (renAtProgram (liftRenP σ) ((projectFirst NB BB).comp (entProgram PortB))).fanout ((projectSecond NB BB).comp (entProgram PortB))

/-- Running the program `renPortProgram σ` on `(p, i)` returns `(σ.run (p.1, i), p.2)`. -/
@[simp] theorem renPortProgram_run (σ : RenProgram I eI) (p : ℕ × Bool) (i : I) : (renPortProgram σ).run (p, i) = (σ.run (p.1, i), p.2) :=
  rfl

/-- **The unbundling junction** (`unbundleNode`), its inner ribbons renamed by `σ`. -/
def unbundleNodeProgram (e₀ w B' : Program I ℕ eI NB) (σ : RenProgram I eI)
    (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) : Program I MacroVertex eI VB :=
  recipeNodeProgram (junctionRecipeProgram e₀ w) (appP (mapWithProgram ξ (renPortProgram σ)) (singleProgram (portP B' true)))

/-- Running the program `unbundleNodeProgram e₀ w B' σ ξ` on `i` returns `unbundleNode (e₀.run i) (w.run
i) (B'.run i) (fun e => σ.run (e, i)) (ξ.run i)`. -/
@[simp] theorem unbundleNodeProgram_run (e₀ w B' : Program I ℕ eI NB) (σ : RenProgram I eI)
    (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (unbundleNodeProgram e₀ w B' σ ξ).run i =
      unbundleNode (e₀.run i) (w.run i) (B'.run i) (fun e => σ.run (e, i)) (ξ.run i) := by
  simp [unbundleNodeProgram, unbundleNode]

/-- The identity renaming. -/
def idRenP : RenProgram I eI := projectFirst NB eI

/-- Running the program `idRenP` on `(e, i)` returns `e`. -/
@[simp] theorem idRenP_run (e : ℕ) (i : I) : (idRenP (eI := eI)).run (e, i) = e := rfl

/-- **A COPY node with its legs** (`copyNode`). -/
def copyNodeProgram (C : CoreLabels) (legs : Program I (List ℕ) eI (listBitEncoding NB)) : Program I MacroVertex eI VB :=
  nodeP C.copy ((mapFramedList ((Program.identity NB).fanout (constant NB BB false))).comp legs)

/-- Running the program `copyNodeProgram (ofTable T) legs` on `i` returns `copyNode T.L (legs.run i)`. -/
theorem copyNodeProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (legs : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (copyNodeProgram (ofTable T) legs).run i = copyNode T.L (legs.run i) := by
  simp [copyNodeProgram, copyNode]
  rfl

/-- A strip node at a shore of the input. -/
def stripAtProgram (C : CoreLabels) (s : Program I Bool eI BB) (a y y' b : Program I ℕ eI NB) : Program I MacroVertex eI VB :=
  ifProgram s (stripNodeProgram C.stripT a y y' b) (stripNodeProgram C.stripF a y y' b)

/-- Running the program `stripAtProgram (ofTable T) s a y y' b` on `i` returns `stripNode (T.strip (s.run
i)) (a.run i) (y.run i) (y'.run i) (b.run i)`. -/
theorem stripAtProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Program I Bool eI BB)
    (a y y' b : Program I ℕ eI NB) (i : I) :
    (stripAtProgram (ofTable T) s a y y' b).run i =
      stripNode (T.strip (s.run i)) (a.run i) (y.run i) (y'.run i) (b.run i) := by
  rw [← ofTable_strip]
  cases hs : s.run i <;> simp [stripAtProgram, CoreLabels.strip, hs]

/-- A corner node at a shore of the input. -/
def cornerAtShoreProgram (C : CoreLabels) (s : Program I Bool eI BB) (a h h' : Program I ℕ eI NB) :
    Program I MacroVertex eI VB :=
  ifProgram s (cornerNodeProgram C.cornerQ a h h') (cornerNodeProgram C.cornerP a h h')

/-- Running the program `cornerAtShoreProgram (ofTable T) s a h h'` on `i` returns `cornerNode (T.L.corner
(s.run i)) (a.run i) (h.run i) (h'.run i)`. -/
theorem cornerAtShoreProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Program I Bool eI BB)
    (a h h' : Program I ℕ eI NB) (i : I) :
    (cornerAtShoreProgram (ofTable T) s a h h').run i = cornerNode (T.L.corner (s.run i)) (a.run i) (h.run i) (h'.run i) := by
  rw [← ofTable_corner]
  cases hs : s.run i <;> simp [cornerAtShoreProgram, CoreLabels.corner, hs]

/-- The strips of a chain at a shore of the input. -/
def linkNodesAtProgram (C : CoreLabels) (s : Program I Bool eI BB) (r : Program I ℕ eI NB)
    (links : Program I (List StripLink) eI linksB) : Program I (List MacroVertex) eI VsB :=
  ifProgram s ((linkNodesProgram C.stripT).comp (r.fanout links)) ((linkNodesProgram C.stripF).comp (r.fanout links))

/-- Running the program `linkNodesAtProgram (ofTable T) s r links` on `i` returns `linkNodes (T.strip
(s.run i)) (r.run i) (links.run i)`. -/
theorem linkNodesAtProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Program I Bool eI BB)
    (r : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB) (i : I) :
    (linkNodesAtProgram (ofTable T) s r links).run i = linkNodes (T.strip (s.run i)) (r.run i) (links.run i) := by
  rw [← ofTable_strip]
  cases hs : s.run i <;> simp [linkNodesAtProgram, CoreLabels.strip, hs]

/-- The end of a chain from its root (`linkEnd`). -/
def linkEndProgram (r : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB) : Program I ℕ eI NB :=
  getDP (lengthProgram links) (linkLegsProgram.comp (r.fanout links)) 0

/-- Running the program `linkEndProgram r links` on `i` returns `linkEnd (r.run i) (links.run i)`. -/
@[simp] theorem linkEndProgram_run (r : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB) (i : I) :
    (linkEndProgram r links).run i = linkEnd (r.run i) (links.run i) := by
  simp [linkEndProgram, linkEnd_eq]

/-- **The nodes of a fringe leaf** (`FringeLeaf.nodes`): its decoder, the strips of its chain and its corner. -/
def leafNodesProgram (C : CoreLabels) (f : Program I FringeLeaf eI fLB) : Program I (List MacroVertex) eI VsB :=
  consP (labelNodeProgram (leafDecoderProgram f) (consP (portP (leafInputProgram f) false) (singleProgram (portP (leafLegProgram f) false))))
    (appP (linkNodesAtProgram C (leafShoreProgram f) (leafLegProgram f) (leafLinksProgram f))
      (singleProgram (cornerAtShoreProgram C (leafShoreProgram f) (linkEndProgram (leafLegProgram f) (leafLinksProgram f)) (leafHostInProgram f)
        (leafHostOutProgram f))))

/-- Running the program `leafNodesProgram (ofTable T) f` on `i` returns `(f.run i).nodes T`. -/
theorem leafNodesProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : Program I FringeLeaf eI fLB) (i : I) :
    (leafNodesProgram (ofTable T) f).run i = (f.run i).nodes T := by
  simp only [leafNodesProgram, consP_run, labelNodeProgram_run, singleProgram_run, portP_run, appP_run, linkNodesAtProgram_run,
    cornerAtShoreProgram_run, linkEndProgram_run, leafDecoderProgram_run, leafInputProgram_run, leafLegProgram_run, leafLinksProgram_run, leafShoreProgram_run,
    leafHostInProgram_run, leafHostOutProgram_run, FringeLeaf.nodes, decoderNode]

/-- **The nodes of a host path** (`fs.flatMap (FringeLeaf.nodes T)`). -/
def pathNodesProgram (C : CoreLabels) (fs : Program I (List FringeLeaf) eI fLsB) : Program I (List MacroVertex) eI VsB :=
  flatMapWithProgram fs (leafNodesProgram C (entProgram fLB))

/-- Running the program `pathNodesProgram (ofTable T) fs` on `i` returns `(fs.run i).flatMap
(FringeLeaf.nodes T)`. -/
theorem pathNodesProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (fs : Program I (List FringeLeaf) eI fLsB)
    (i : I) : (pathNodesProgram (ofTable T) fs).run i = (fs.run i).flatMap (FringeLeaf.nodes T) := by
  simp only [pathNodesProgram, flatMapWithProgram_run, leafNodesProgram_run, entProgram_run]

end Ctx

end SymPlGH.Record.Direct.CoreProg
