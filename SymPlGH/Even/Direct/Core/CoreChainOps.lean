module

public import SymPlGH.Even.Direct.Core.CoreLeafOps
public import SymPlGH.Even.Direct.Bigon.BigonClose
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAData
public import SymPlGH.Even.Direct.Leaf.LeafPetalDesign
public import SymPlGH.Even.Direct.MoveStrip
public import SymPlGH.Even.Direct.ClearOpt
public import SymPlGH.Even.Direct.Bigon.BigonSetup

/-!
# Chains of strips, crossings and fresh ribbons of the writers, as programs

Lemmas 14.7 and 14.8, Theorem 14.10 and Lemma 14.23: the clearing of a stem
moves a bundled strip through a COPY node along a chain of new legs and wires (`clearChain`), written as strips
(`stripChain`) and read back as links (`clearLinks`, `clearLeg`, `revChain`); a bundling reads the crossings of a
chain (`chainCross`) and renames its outer ribbons to the inner ones (`chainPartner`); a chain is read from its other
end (`revLinks`); the new ribbons of a step get the addresses of the words they read (`moveStripFresh`,
`bundlePassFresh`); and the concatenated word of crossings is appended to the word program (`Macro.withCross`, read at
`Macro.crossAt`). Every recursive definition has a closed form by maps, zips and positions (`clearChain_eq`,
`stripChain_eq`, `clearLinks_eq`, `revLinks_eq`, `chainMiddles_eq`), and every operation is a program here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run appP appP_run
  singleProgram singleProgram_run consP consP_run notP notP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.ReplayTable (revChain)

/-! ## Closed forms -/

/-- The internal `Y` ribbons of a chain are its outputs but the last. -/
theorem chainMiddles_eq : ∀ ts : List (ℕ × ℕ × ℕ), chainMiddles ts = (ts.map (·.2.2)).dropLast
  | [] => rfl
  | [_] => rfl
  | (_, _, w) :: t :: rest => by
      rw [chainMiddles, chainMiddles_eq (t :: rest)]
      simp [List.dropLast_cons_cons]

/-- **The strips of a chain, strip by strip**: every strip reads the output of the one before. -/
theorem stripChain_eq (label : ℕ) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    stripChain label yIn ts = (ts.zip (yIn :: ts.map (·.2.2))).map fun p => stripNode label p.1.1 p.2 p.1.2.2 p.1.2.1
  | _, [] => rfl
  | yIn, (o, f, w) :: rest => by
      rw [stripChain, stripChain_eq label w rest]
      simp

/-- **The links written by a clearing chain, link by link.** -/
theorem clearLinks_eq : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    clearLinks yIn ts = (ts.zip (yIn :: ts.map (·.2.2))).map fun p => (p.1.1, (p.2, p.1.2.2, p.1.1, false))
  | _, [] => rfl
  | yIn, (o, f, w) :: rest => by
      rw [clearLinks, clearLinks_eq w rest]
      simp

/-- **A chain read from its other end, link by link**: every link goes back to the leg before it. -/
theorem revLinks_eq : ∀ (prev : ℕ) (links : List StripLink),
    revLinks prev links =
      ((links.zip (prev :: links.map (·.2.2.1))).map fun p => (p.1.1, p.1.2.1, p.2, !p.1.2.2.2)).reverse
  | _, [] => rfl
  | prev, (y₁, y₂, next, fr) :: rest => by
      rw [revLinks, revLinks_eq next rest]
      simp

/-- **The chain of a clearing, leg by leg**: the `k`-th leg gets the slots `i + 2k + 1` and `i + 2k + 2`. -/
theorem clearChain_eq (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ),
    clearChain base K os i =
      os.mapIdx fun k o => (o, sweepName base K (i + 2 * k + 1), sweepName base K (i + 2 * k + 2))
  | [], _ => rfl
  | o :: os, i => by
      rw [clearChain, clearChain_eq base K os (i + 2), List.mapIdx_cons]
      simp only [List.cons.injEq]
      refine ⟨by simp, ?_⟩
      congr 1
      funext k o'
      have e1 : i + 2 + 2 * k + 1 = i + 2 * (k + 1) + 1 := by ring
      have e2 : i + 2 + 2 * k + 2 = i + 2 * (k + 1) + 2 := by ring
      rw [e1, e2]

/-- The new leg of a clearing chain at an old leg, read off the table of the chain. -/
theorem clearLeg_eq (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) :
    clearLeg ts r = ((ts.map fun t => (t.1, t.2.1)).lookup r).getD r := by
  rw [clearLeg, find?_map_eq_lookup (fun t : ℕ × ℕ × ℕ => t.1) (fun t => t.2.1) r ts]

/-- The partner of an outside ribbon of a chain, read off the table of the chain. -/
theorem chainPartner_eq (links : List StripLink) (e : ℕ) :
    chainPartner links e = ((links.map fun l => (linkOuter l, linkInner l)).lookup e).getD e := by
  rw [← find?_map_eq_lookup linkOuter linkInner e links, chainPartner]
  cases links.find? fun l => linkOuter l = e <;> rfl

/-- The address of a ribbon is read off the ribbon table. -/
theorem address_eq_tableAddr (m : Macro) : m.address = tableAddr m.2.1 := rfl

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- The encoding of the triples of a chain. -/
abbrev tripB : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- The encoding of a chain of triples. -/
abbrev tripsB : BitEncoding (List (ℕ × ℕ × ℕ)) := listBitEncoding tripB

/-- The encoding of a list of numbers. -/
abbrev nsB : BitEncoding (List ℕ) := listBitEncoding NB

/-! ## Links -/

/-- The flag of a link. -/
def linkFlagProgram : Program StripLink Bool LinkB BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp (projectSecond NB _))

/-- The first `Y` ribbon of a link. -/
def linkY₁P : Program StripLink ℕ LinkB NB := projectFirst NB _

/-- The second `Y` ribbon of a link. -/
def linkY₂P : Program StripLink ℕ LinkB NB := (projectFirst NB _).comp (projectSecond NB _)

/-- Running the program `linkFlagProgram` on `l` returns `l.2.2.2`. -/
@[simp] theorem linkFlagProgram_run (l : StripLink) : linkFlagProgram.run l = l.2.2.2 := rfl
/-- Running the program `linkY₁P` on `l` returns `l.1`. -/
@[simp] theorem linkY₁P_run (l : StripLink) : linkY₁P.run l = l.1 := rfl
/-- Running the program `linkY₂P` on `l` returns `l.2.1`. -/
@[simp] theorem linkY₂P_run (l : StripLink) : linkY₂P.run l = l.2.1 := rfl

/-- The outer `Y` ribbon of a link (`linkOuter`). -/
def linkOuterProgram : Program StripLink ℕ LinkB NB := ifProgram linkFlagProgram linkY₂P linkY₁P

/-- Running the program `linkOuterProgram` on `l` returns `linkOuter l`. -/
@[simp] theorem linkOuterProgram_run (l : StripLink) : linkOuterProgram.run l = linkOuter l := by
  obtain ⟨y₁, y₂, nx, fr⟩ := l
  cases fr <;> rfl

/-- The inner `Y` ribbon of a link (`linkInner`). -/
def linkInnerProgram : Program StripLink ℕ LinkB NB := ifProgram linkFlagProgram linkY₁P linkY₂P

/-- Running the program `linkInnerProgram` on `l` returns `linkInner l`. -/
@[simp] theorem linkInnerProgram_run (l : StripLink) : linkInnerProgram.run l = linkInner l := by
  obtain ⟨y₁, y₂, nx, fr⟩ := l
  cases fr <;> rfl

/-- **The crossings of a chain** (`chainCross`). -/
def chainCrossProgram (links : Program I (List StripLink) eI linksB) :
    Program I (List (ℕ × Bool)) eI (listBitEncoding PortB) :=
  (mapFramedList (linkOuterProgram.fanout (notP linkFlagProgram))).comp links

/-- Running the program `chainCrossProgram links` on `i` returns `chainCross (links.run i)`. -/
@[simp] theorem chainCrossProgram_run (links : Program I (List StripLink) eI linksB) (i : I) :
    (chainCrossProgram links).run i = chainCross (links.run i) := by
  simp [chainCrossProgram, chainCross]

/-- **The partners of the outside ribbons of a chain** (`chainPartner`), a renaming. -/
def chainPartnerProgram (links : Program I (List StripLink) eI linksB) : RenProgram I eI :=
  lookupDP (entProgram NB) (inProgram ((mapFramedList (linkOuterProgram.fanout linkInnerProgram)).comp links)) (entProgram NB)

/-- Running the program `chainPartnerProgram links` on `(e, i)` returns `chainPartner (links.run i) e`. -/
@[simp] theorem chainPartnerProgram_run (links : Program I (List StripLink) eI linksB) (e : ℕ) (i : I) :
    (chainPartnerProgram links).run (e, i) = chainPartner (links.run i) e := by
  rw [chainPartner_eq]
  have h : (linkOuterProgram.fanout linkInnerProgram).run = fun l => (linkOuter l, linkInner l) := funext fun l => by simp
  simp [chainPartnerProgram, h]

/-- **A chain read from its other end** (`revLinks`). -/
def revLinksProgram (prev : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB) :
    Program I (List StripLink) eI linksB :=
  let l : Program (StripLink × ℕ) StripLink (prodBitEncoding LinkB NB) LinkB := projectFirst LinkB NB
  let body : Program (StripLink × ℕ) StripLink (prodBitEncoding LinkB NB) LinkB :=
    (linkY₁P.comp l).fanout ((linkY₂P.comp l).fanout ((projectSecond LinkB NB).fanout (notP (linkFlagProgram.comp l))))
  revProgram ((mapFramedList body).comp (zipP 0 links (consP prev ((mapFramedList nextP).comp links))))

/-- Running the program `revLinksProgram prev links` on `i` returns `revLinks (prev.run i) (links.run i)`. -/
@[simp] theorem revLinksProgram_run (prev : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB) (i : I) :
    (revLinksProgram prev links).run i = revLinks (prev.run i) (links.run i) := by
  rw [revLinks_eq]
  simp [revLinksProgram]
  rfl

/-! ## Chains of a clearing -/

/-- The old legs of a chain. -/
def chainOldsProgram (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List ℕ) eI nsB :=
  (mapFramedList (projectFirst NB _)).comp ts

/-- The new legs of a chain. -/
def chainNewsProgram (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List ℕ) eI nsB :=
  (mapFramedList ((projectFirst NB NB).comp (projectSecond NB _))).comp ts

/-- The outputs of a chain. -/
def chainOutsProgram (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List ℕ) eI nsB :=
  (mapFramedList ((projectSecond NB NB).comp (projectSecond NB _))).comp ts

/-- Running the program `chainOldsProgram ts` on `i` returns `(ts.run i).map (·.1)`. -/
@[simp] theorem chainOldsProgram_run (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (chainOldsProgram ts).run i = (ts.run i).map (·.1) := rfl
/-- Running the program `chainNewsProgram ts` on `i` returns `(ts.run i).map (·.2.1)`. -/
@[simp] theorem chainNewsProgram_run (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (chainNewsProgram ts).run i = (ts.run i).map (·.2.1) := rfl
/-- Running the program `chainOutsProgram ts` on `i` returns `(ts.run i).map (·.2.2)`. -/
@[simp] theorem chainOutsProgram_run (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (chainOutsProgram ts).run i = (ts.run i).map (·.2.2) := rfl

/-- **The chain of a clearing through the legs `os`** (`clearChain`), in the slots of the step `kk` from `i₀`. -/
def clearChainProgram (b kk : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB) (i₀ : Program I ℕ eI NB) :
    Program I (List (ℕ × ℕ × ℕ)) eI tripsB :=
  let k : Program ((ℕ × ℕ) × I) ℕ (prodBitEncoding (prodBitEncoding NB NB) eI) NB := (projectFirst NB NB).comp (entProgram _)
  let o : Program ((ℕ × ℕ) × I) ℕ (prodBitEncoding (prodBitEncoding NB NB) eI) NB := (projectSecond NB NB).comp (entProgram _)
  let j := addP (inProgram i₀) (natMulProgram (natProgram 2) k)
  mapWithProgram (enumProgram os) (o.fanout ((sweepNameProgram (inProgram b) (inProgram kk) (addP j (natProgram 1))).fanout
    (sweepNameProgram (inProgram b) (inProgram kk) (addP j (natProgram 2)))))

/-- Running the program `clearChainProgram b kk os i₀` on `i` returns `clearChain (b.run i) (kk.run i)
(os.run i) (i₀.run i)`. -/
@[simp] theorem clearChainProgram_run (b kk : Program I ℕ eI NB) (os : Program I (List ℕ) eI nsB) (i₀ : Program I ℕ eI NB)
    (i : I) : (clearChainProgram b kk os i₀).run i = clearChain (b.run i) (kk.run i) (os.run i) (i₀.run i) := by
  rw [clearChain_eq]
  simp only [clearChainProgram, mapWithProgram_run, enumProgram_run, map_mapIdx_eq]
  congr 1
  funext k o
  simp

/-- **The internal `Y` ribbons of a chain** (`chainMiddles`). -/
def chainMiddlesProgram (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List ℕ) eI nsB :=
  (dropLastFramedList NB).comp (chainOutsProgram ts)

/-- Running the program `chainMiddlesProgram ts` on `i` returns `chainMiddles (ts.run i)`. -/
@[simp] theorem chainMiddlesProgram_run (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (chainMiddlesProgram ts).run i = chainMiddles (ts.run i) := by
  rw [chainMiddles_eq]
  simp [chainMiddlesProgram]

/-- The triples of a chain with the `Y` ribbon each strip reads. -/
def chainInsProgram (yIn : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) :
    Program I (List ((ℕ × ℕ × ℕ) × ℕ)) eI (listBitEncoding (prodBitEncoding tripB NB)) :=
  zipP 0 ts (consP yIn (chainOutsProgram ts))

/-- Running the program `chainInsProgram yIn ts` on `i` returns `(ts.run i).zip (yIn.run i :: (ts.run
i).map (·.2.2))`. -/
@[simp] theorem chainInsProgram_run (yIn : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (chainInsProgram yIn ts).run i = (ts.run i).zip (yIn.run i :: (ts.run i).map (·.2.2)) := by
  simp [chainInsProgram]

/-- **The strips of a chain** at a shore (`stripChain`). -/
def stripChainProgram (C : CoreLabels) (s : Program I Bool eI BB) (yIn : Program I ℕ eI NB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List MacroVertex) eI VsB :=
  let p : Program (((ℕ × ℕ × ℕ) × ℕ) × I) ((ℕ × ℕ × ℕ) × ℕ) (prodBitEncoding (prodBitEncoding tripB NB) eI)
    (prodBitEncoding tripB NB) := entProgram _
  let t := (projectFirst tripB NB).comp p
  mapWithProgram (chainInsProgram yIn ts) (stripAtProgram C (inProgram s) ((projectFirst NB _).comp t) ((projectSecond tripB NB).comp p)
    ((projectSecond NB NB).comp ((projectSecond NB _).comp t))
    ((projectFirst NB NB).comp ((projectSecond NB _).comp t)))

/-- Running the program `stripChainProgram (ofTable T) s yIn ts` on `i` returns `stripChain (T.strip
(s.run i)) (yIn.run i) (ts.run i)`. -/
theorem stripChainProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Program I Bool eI BB)
    (yIn : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (stripChainProgram (ofTable T) s yIn ts).run i = stripChain (T.strip (s.run i)) (yIn.run i) (ts.run i) := by
  rw [stripChain_eq]
  simp only [stripChainProgram, mapWithProgram_run, chainInsProgram_run, stripAtProgram_run]
  rfl

/-- **The links written by a clearing chain** (`clearLinks`). -/
def clearLinksProgram (yIn : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) :
    Program I (List (ℕ × StripLink)) eI (listBitEncoding (prodBitEncoding NB LinkB)) :=
  let p : Program ((ℕ × ℕ × ℕ) × ℕ) ((ℕ × ℕ × ℕ) × ℕ) (prodBitEncoding tripB NB) (prodBitEncoding tripB NB) :=
    Program.identity _
  let t := (projectFirst tripB NB).comp p
  let o := (projectFirst NB _).comp t
  (mapFramedList (o.fanout (((projectSecond tripB NB).comp p).fanout
    (((projectSecond NB NB).comp ((projectSecond NB _).comp t)).fanout (o.fanout (constant _ BB false)))))).comp
    (chainInsProgram yIn ts)

/-- Running the program `clearLinksProgram yIn ts` on `i` returns `clearLinks (yIn.run i) (ts.run i)`. -/
@[simp] theorem clearLinksProgram_run (yIn : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (clearLinksProgram yIn ts).run i = clearLinks (yIn.run i) (ts.run i) := by
  rw [clearLinks_eq]
  simp [clearLinksProgram]

/-- **The new leg of a clearing chain at an old leg** (`clearLeg`), a renaming. -/
def clearLegProgram (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : RenProgram I eI :=
  lookupDP (entProgram NB) (inProgram ((mapFramedList ((projectFirst NB _).fanout ((projectFirst NB NB).comp
    (projectSecond NB _)))).comp ts)) (entProgram NB)

/-- Running the program `clearLegProgram ts` on `(r, i)` returns `clearLeg (ts.run i) r`. -/
@[simp] theorem clearLegProgram_run (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (r : ℕ) (i : I) :
    (clearLegProgram ts).run (r, i) = clearLeg (ts.run i) r := by
  rw [clearLeg_eq]
  simp [clearLegProgram]
  rfl

/-- **A clearing chain read from the last other leg** (`revChain`). -/
def revChainProgram (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List (ℕ × ℕ × ℕ)) eI tripsB :=
  zipP 0 (revProgram (chainOldsProgram ts)) (zipP 0 (revProgram (chainNewsProgram ts)) (chainOutsProgram ts))

/-- Running the program `revChainProgram ts` on `i` returns `revChain (ts.run i)`. -/
@[simp] theorem revChainProgram_run (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (revChainProgram ts).run i = revChain (ts.run i) := by
  simp [revChainProgram, revChain]

/-! ## Words of crossings and fresh ribbons -/

/-- The word program of a drawing. -/
def wordsP (m : Program I Macro eI MB) : Program I WordProgram eI WPB := (projectFirst WPB _).comp m

/-- The ribbon table of a drawing. -/
def ribsProgram (m : Program I Macro eI MB) : Program I (List (ℕ × ℕ)) eI ribB :=
  (projectFirst ribB VsB).comp ((projectSecond WPB _).comp m)

/-- The nodes of a drawing. -/
def nodesP (m : Program I Macro eI MB) : Program I (List MacroVertex) eI VsB :=
  (projectSecond ribB VsB).comp ((projectSecond WPB _).comp m)

/-- Running the program `wordsP m` on `i` returns `(m.run i).1`. -/
@[simp] theorem wordsP_run (m : Program I Macro eI MB) (i : I) : (wordsP m).run i = (m.run i).1 := rfl
/-- Running the program `ribsProgram m` on `i` returns `(m.run i).2.1`. -/
@[simp] theorem ribsProgram_run (m : Program I Macro eI MB) (i : I) : (ribsProgram m).run i = (m.run i).2.1 := rfl
/-- Running the program `nodesP m` on `i` returns `(m.run i).2.2`. -/
@[simp] theorem nodesP_run (m : Program I Macro eI MB) (i : I) : (nodesP m).run i = (m.run i).2.2 := rfl

/-- The address of a ribbon of a drawing (`Macro.address`). -/
def addressProgram (m : Program I Macro eI MB) (e : Program I ℕ eI NB) : Program I ℕ eI NB :=
  tableAddrProgram.comp (e.fanout (ribsProgram m))

/-- Running the program `addressProgram m e` on `i` returns `(m.run i).address (e.run i)`. -/
@[simp] theorem addressProgram_run (m : Program I Macro eI MB) (e : Program I ℕ eI NB) (i : I) :
    (addressProgram m e).run i = (m.run i).address (e.run i) := by
  simp [addressProgram, address_eq_tableAddr]

/-- The nodes of the concatenated word of the crossings `ξ`, after the word program of a drawing. -/
def crossNodesProgram (m : Program I Macro eI MB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I WordProgram eI WPB :=
  crossProgram.comp (((lengthProgram (wordsP m)).fanout ξ).fanout (ribsProgram m))

/-- Running the program `crossNodesProgram m ξ` on `i` returns `crossNodes (m.run i).address (m.run
i).1.length (ξ.run i)`. -/
@[simp] theorem crossNodesProgram_run (m : Program I Macro eI MB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB))
    (i : I) : (crossNodesProgram m ξ).run i = crossNodes (m.run i).address (m.run i).1.length (ξ.run i) := by
  simp only [crossNodesProgram, Program.comp_run, Program.fanout_run, crossProgram_run, lengthProgram_run, wordsP_run, ribsProgram_run,
    address_eq_tableAddr]

/-- **The drawing with the concatenated word of the crossings appended** (`Macro.withCross`). -/
def withCrossProgram (m : Program I Macro eI MB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I Macro eI MB :=
  (appP (wordsP m) (crossNodesProgram m ξ)).fanout ((projectSecond WPB _).comp m)

/-- Running the program `withCrossProgram m ξ` on `i` returns `(m.run i).withCross (ξ.run i)`. -/
@[simp] theorem withCrossProgram_run (m : Program I Macro eI MB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB))
    (i : I) : (withCrossProgram m ξ).run i = (m.run i).withCross (ξ.run i) := by
  simp [withCrossProgram, Macro.withCross, Macro.extendWords]

/-- **The address of the concatenated word of the crossings** (`Macro.crossAt`). -/
def crossAtProgram (m : Program I Macro eI MB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) :
    Program I ℕ eI NB :=
  subP (addP (lengthProgram (wordsP m)) (lengthProgram (crossNodesProgram m ξ))) (natProgram 1)

/-- Running the program `crossAtProgram m ξ` on `i` returns `(m.run i).crossAt (ξ.run i)`. -/
@[simp] theorem crossAtProgram_run (m : Program I Macro eI MB) (ξ : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB))
    (i : I) : (crossAtProgram m ξ).run i = (m.run i).crossAt (ξ.run i) := by
  simp [crossAtProgram, Macro.crossAt, crossAddress]

/-- **The fresh ribbons of a moved strip** (`moveStripFresh`): the new legs read the word of `e₀`, the internal
wires the word of `y`. -/
def moveStripFreshProgram (m : Program I Macro eI MB) (e₀ y : Program I ℕ eI NB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) : Program I (List (ℕ × ℕ)) eI ribB :=
  appP (mapWithProgram (chainNewsProgram ts) ((entProgram NB).fanout (inProgram (addressProgram m e₀))))
    (mapWithProgram (chainMiddlesProgram ts) ((entProgram NB).fanout (inProgram (addressProgram m y))))

/-- Running the program `moveStripFreshProgram m e₀ y ts` on `i` returns `moveStripFresh (m.run i) (e₀.run
i) (y.run i) (ts.run i)`. -/
@[simp] theorem moveStripFreshProgram_run (m : Program I Macro eI MB) (e₀ y : Program I ℕ eI NB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI tripsB) (i : I) :
    (moveStripFreshProgram m e₀ y ts).run i = moveStripFresh (m.run i) (e₀.run i) (y.run i) (ts.run i) := by
  simp [moveStripFreshProgram, moveStripFresh, Macro.address]

/-- The ribbons of a list with their addresses in a drawing, renamed. -/
def addressedProgram (m : Program I Macro eI MB) (σ : RenProgram I eI) (es : Program I (List ℕ) eI nsB) :
    Program I (List (ℕ × ℕ)) eI ribB :=
  mapWithProgram es ((renAtProgram (liftRenP σ) (entProgram NB)).fanout (addressProgram (inProgram m) (entProgram NB)))

/-- Running the program `addressedProgram m σ es` on `i` returns `(es.run i).map fun e => (σ.run (e, i),
(m.run i).address e)`. -/
@[simp] theorem addressedProgram_run (m : Program I Macro eI MB) (σ : RenProgram I eI) (es : Program I (List ℕ) eI nsB) (i : I) :
    (addressedProgram m σ es).run i = (es.run i).map fun e => (σ.run (e, i), (m.run i).address e) := by
  simp [addressedProgram]

/-- **The fresh ribbons of a corner pass** (`bundlePassFresh`). -/
def bundlePassFreshProgram (m : Program I Macro eI MB) (σ : RenProgram I eI) (es : Program I (List ℕ) eI nsB)
    (ℓ g B B' w : Program I ℕ eI NB) (Is : Program I (List ℕ) eI nsB) : Program I (List (ℕ × ℕ)) eI ribB :=
  appP (addressedProgram m σ es) (appP (consP (g.fanout (addressProgram m ℓ)) (consP (B.fanout w) (singleProgram (B'.fanout w))))
    (addressedProgram m idRenP Is))

/-- Running the program `bundlePassFreshProgram m σ es ℓ g B B' w Is` on `i` returns the value of
`bundlePassFresh` given in the statement. -/
@[simp] theorem bundlePassFreshProgram_run (m : Program I Macro eI MB) (σ : RenProgram I eI) (es : Program I (List ℕ) eI nsB)
    (ℓ g B B' w : Program I ℕ eI NB) (Is : Program I (List ℕ) eI nsB) (i : I) :
    (bundlePassFreshProgram m σ es ℓ g B B' w Is).run i = bundlePassFresh (m.run i) (fun e => σ.run (e, i)) (es.run i)
      (ℓ.run i) (g.run i) (B.run i) (B'.run i) (w.run i) (Is.run i) := by
  simp [bundlePassFreshProgram, bundlePassFresh]

end Ctx

end SymPlGH.Record.Direct.CoreProg
