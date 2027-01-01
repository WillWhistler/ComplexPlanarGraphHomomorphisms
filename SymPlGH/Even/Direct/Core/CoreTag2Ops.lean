module

public import SymPlGH.Even.Direct.Core.CoreTag1Prog
public import SymPlGH.Even.Direct.Tag2SweepFold

/-!
# The steps of the move of tag 2 as programs

Lemmas 14.9, 14.11 and 14.34. The steps the writers of
the black leaf petal add to those of tag 1 are programs on the drawing: the grafts of a leaf before and after a corner
(`graftBeforeProgram`, `graftAfterProgram`), the contraction of a chain at a COPY node of one leg and the preparation of an endpoint
of degree two (`dropChainProgram`, `leafPrepareProgram`), the deletions of a corner reading its own host ribbon and of a lone corner
(`deleteLoopProgram`, `deleteLoneCornerProgram`), the merge of the stem of an endpoint into the host identity (`mergeStemProgram`), and
the closings by the endpoints that received grafts (`close2Program`, `closeBareProgram`, `closeDigonProgram`) with their events
(`closeDigonEventsProgram`). An endpoint of degree two is read as an endpoint of a slide (`SlideSide.toGraft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run notP notP_run)

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- The strip of an endpoint as a chain of one link. -/
def sideLinkProgram (U : Program I SlideSide eI SideB) : Program I (List StripLink) eI linksB :=
  singleProgram ((sdY1Program U).fanout ((sdY2Program U).fanout ((sdLP U).fanout (constant _ BB false))))

/-- Running the program `sideLinkProgram U` on `i` returns `[((U.run i).y₁, (U.run i).y₂, (U.run i).ℓ,
false)]`. -/
@[simp] theorem sideLinkProgram_run (U : Program I SlideSide eI SideB) (i : I) :
    (sideLinkProgram U).run i = [((U.run i).y₁, (U.run i).y₂, (U.run i).ℓ, false)] := by
  simp [sideLinkProgram]

/-- **The nodes of a grafted leaf** (`ReplayTable.graftNodes`): its decoder and its chain with one more strip. -/
def graftLeafNodesProgram (C : CoreLabels) (f : Program I FringeLeaf eI fLB) (y y' g : Program I ℕ eI NB) :
    Program I (List MacroVertex) eI VsB :=
  consP (labelNodeProgram (leafDecoderProgram f) (consP (portP (leafInputProgram f) false) (singleProgram (portP (leafLegProgram f) false))))
    (linkNodesAtProgram C (leafShoreProgram f) (leafLegProgram f)
      (appP (leafLinksProgram f) (singleProgram (y.fanout (y'.fanout (g.fanout (constant _ BB true)))))))

/-- Running the program `graftLeafNodesProgram (ofTable T) f y y' g` on `i` returns `T.graftNodes (f.run
i) (y.run i) (y'.run i) (g.run i)`. -/
theorem graftLeafNodesProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : Program I FringeLeaf eI fLB)
    (y y' g : Program I ℕ eI NB) (i : I) :
    (graftLeafNodesProgram (ofTable T) f y y' g).run i = T.graftNodes (f.run i) (y.run i) (y'.run i) (g.run i) := by
  simp only [graftLeafNodesProgram, consP_run, labelNodeProgram_run, singleProgram_run, portP_run, linkNodesAtProgram_run, appP_run,
    Program.fanout_run, constant_run, leafDecoderProgram_run, leafInputProgram_run, leafLegProgram_run, leafLinksProgram_run, leafShoreProgram_run,
    ReplayTable.graftNodes, decoderNode]

/-- **The fresh ribbons of a graft** (`graftFresh`). -/
def graftFreshProgram (m : Program I Macro eI MB) (f : Program I FringeLeaf eI fLB) (nA ℓA ym y g : Program I ℕ eI NB) :
    Program I (List (ℕ × ℕ)) eI ribB :=
  appP (appP (consP (nA.fanout (addressProgram m nA)) (consP (ℓA.fanout (addressProgram m ℓA))
      (singleProgram (ym.fanout (addressProgram m y)))))
    (addressedProgram m idRenP (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f)))))
    (singleProgram (g.fanout (addressProgram m (leafLegProgram f))))

/-- Running the program `graftFreshProgram m f nA ℓA ym y g` on `i` returns the value of `graftFresh`
given in the statement. -/
@[simp] theorem graftFreshProgram_run (m : Program I Macro eI MB) (f : Program I FringeLeaf eI fLB)
    (nA ℓA ym y g : Program I ℕ eI NB) (i : I) :
    (graftFreshProgram m f nA ℓA ym y g).run i =
      graftFresh (m.run i) (f.run i) (nA.run i) (ℓA.run i) (ym.run i) (y.run i) (g.run i) := by
  simp [graftFreshProgram, graftFresh]

/-- **The graft of a leaf before the corner of `A`** (`ReplayTable.graftBefore`). -/
def graftBeforeProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (f : Program I FringeLeaf eI fLB) (ℓA nA y₁ y₂ ym hin hmid hout g : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  replaceProgram m
    (consP (copyNodeProgram C (consP nA others)) (consP (stripAtProgram C s ℓA y₁ y₂ nA)
      (appP (leafNodesProgram C f) (singleProgram (cornerAtShoreProgram C s ℓA hmid hout)))))
    (consP (copyNodeProgram C (consP nA (appP others (singleProgram g)))) (consP (stripAtProgram C s ℓA y₁ ym nA)
      (consP (cornerAtShoreProgram C s ℓA hin hout) (graftLeafNodesProgram C f ym y₂ g))))
    (consP nA (consP ℓA (consP hmid (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f))))))
    (graftFreshProgram m f nA ℓA ym y₂ g)

/-- Running the program of the graft before a plane returns the graft of the table. -/
theorem graftBeforeProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (f : Program I FringeLeaf eI fLB) (ℓA nA y₁ y₂ ym hin hmid hout g : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) (i : I) :
    (graftBeforeProgram (ofTable T) m s f ℓA nA y₁ y₂ ym hin hmid hout g others).run i =
      T.graftBefore (m.run i) (s.run i) (f.run i) (ℓA.run i) (nA.run i) (y₁.run i) (y₂.run i) (ym.run i) (hin.run i)
        (hmid.run i) (hout.run i) (g.run i) (others.run i) := by
  simp only [graftBeforeProgram, replaceProgram_run, consP_run, singleProgram_run, appP_run, copyNodeProgram_run, stripAtProgram_run,
    cornerAtShoreProgram_run, leafNodesProgram_run, graftLeafNodesProgram_run, Program.comp_run, Program.fanout_run, linkLegsProgram_run,
    leafLegProgram_run, leafLinksProgram_run, graftFreshProgram_run, ReplayTable.graftBefore, ReplayTable.graftBeforeOld,
    ReplayTable.graftBeforeNew]

/-- **The graft of a leaf after the corner of `A`** (`ReplayTable.graftAfter`). -/
def graftAfterProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (f : Program I FringeLeaf eI fLB) (ℓA nA y₁ y₂ ym hin hmid hout g : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  replaceProgram m
    (consP (copyNodeProgram C (consP nA others)) (consP (stripAtProgram C s ℓA y₁ y₂ nA)
      (consP (cornerAtShoreProgram C s ℓA hin hmid) (leafNodesProgram C f))))
    (consP (copyNodeProgram C (consP nA (consP g others))) (consP (stripAtProgram C s ℓA ym y₂ nA)
      (consP (cornerAtShoreProgram C s ℓA hin hout) (graftLeafNodesProgram C f y₁ ym g))))
    (consP nA (consP ℓA (consP hmid (linkLegsProgram.comp ((leafLegProgram f).fanout (leafLinksProgram f))))))
    (graftFreshProgram m f nA ℓA ym y₁ g)

/-- Running the program of the graft after a plane returns the graft of the table. -/
theorem graftAfterProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (f : Program I FringeLeaf eI fLB) (ℓA nA y₁ y₂ ym hin hmid hout g : Program I ℕ eI NB)
    (others : Program I (List ℕ) eI nsB) (i : I) :
    (graftAfterProgram (ofTable T) m s f ℓA nA y₁ y₂ ym hin hmid hout g others).run i =
      T.graftAfter (m.run i) (s.run i) (f.run i) (ℓA.run i) (nA.run i) (y₁.run i) (y₂.run i) (ym.run i) (hin.run i)
        (hmid.run i) (hout.run i) (g.run i) (others.run i) := by
  simp only [graftAfterProgram, replaceProgram_run, consP_run, copyNodeProgram_run, stripAtProgram_run, cornerAtShoreProgram_run,
    leafNodesProgram_run, graftLeafNodesProgram_run, Program.comp_run, Program.fanout_run, linkLegsProgram_run, leafLegProgram_run,
    leafLinksProgram_run, graftFreshProgram_run, ReplayTable.graftAfter, ReplayTable.graftAfterOld, ReplayTable.graftAfterNew]

/-- The pairs of `Y` ribbons of a chain (`chainPairs`). -/
def chainPairsProgram (links : Program I (List StripLink) eI linksB) : Program I (List (ℕ × ℕ)) eI ribB :=
  mapWithProgram links ((linkY₁P.comp (entProgram LinkB)).fanout (linkY₂P.comp (entProgram LinkB)))

/-- Running the program `chainPairsProgram links` on `i` returns `ReplayTable.chainPairs (links.run i)`. -/
@[simp] theorem chainPairsProgram_run (links : Program I (List StripLink) eI linksB) (i : I) :
    (chainPairsProgram links).run i = ReplayTable.chainPairs (links.run i) := by
  simp [chainPairsProgram, ReplayTable.chainPairs]

/-- **The chain on a COPY node of one leg, contracted** (`ReplayTable.dropChain`). -/
def dropChainProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (r₀ : Program I ℕ eI NB)
    (links : Program I (List StripLink) eI linksB) : Program I Macro eI MB :=
  let legs := linkLegsProgram.comp (r₀.fanout links)
  let m' := mergeRegionProgram.comp (m.fanout ((consP (copyNodeProgram C (singleProgram r₀)) (linkNodesAtProgram C s r₀ links)).fanout
    ((takeP (subP (lengthProgram legs) (natProgram 1)) legs).fanout (chainPairsProgram links))))
  (wordsP m').fanout ((ribsProgram m').fanout (appP (nodesP m') (singleProgram (copyNodeProgram C (singleProgram (linkEndProgram r₀ links))))))

/-- Running the program `dropChainProgram (ofTable T) m s r₀ links` on `i` returns `T.dropChain (m.run i)
(s.run i) (r₀.run i) (links.run i)`. -/
theorem dropChainProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (r₀ : Program I ℕ eI NB) (links : Program I (List StripLink) eI linksB) (i : I) :
    (dropChainProgram (ofTable T) m s r₀ links).run i = T.dropChain (m.run i) (s.run i) (r₀.run i) (links.run i) := by
  simp only [dropChainProgram, Program.fanout_run, Program.comp_run, wordsP_run, ribsProgram_run, nodesP_run, appP_run,
    singleProgram_run, copyNodeProgram_run, mergeRegionProgram_run, consP_run, linkNodesAtProgram_run, takeP_run, subP_run, lengthProgram_run,
    natProgram_run, linkLegsProgram_run, chainPairsProgram_run, linkEndProgram_run, ReplayTable.dropChain, ← List.dropLast_eq_take]

/-- **The preparation of an endpoint of degree two** (`ReplayTable.leafPrepare`). -/
def leafPrepareProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (r : Program I ℕ eI NB)
    (La : Program I (List StripLink) eI linksB) (base K e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  insertStripPC C (dropChainProgram C m s r La) s (linkEndProgram r La) (sweepNameProgram base K (natProgram 0)) (sweepNameProgram base K (natProgram 1))
    (sweepNameProgram base K (natProgram 2)) e₀ (constant _ _ [])

/-- Running the program `leafPrepareProgram (ofTable T) m s r La base K e₀` on `i` returns the value of
`T.leafPrepare` given in the statement. -/
theorem leafPrepareProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (r : Program I ℕ eI NB) (La : Program I (List StripLink) eI linksB)
    (base K e₀ : Program I ℕ eI NB) (i : I) :
    (leafPrepareProgram (ofTable T) m s r La base K e₀).run i =
      T.leafPrepare (m.run i) (s.run i) (r.run i) (La.run i) (base.run i) (K.run i) (e₀.run i) := by
  simp only [leafPrepareProgram, insertStripPC_run, dropChainProgram_run, linkEndProgram_run, sweepNameProgram_run, natProgram_run, constant_run,
    ReplayTable.leafPrepare]

/-- **The deletion of a corner reading its own host ribbon, with its COPY leg** (`ReplayTable.deleteLoop`). -/
def deleteLoopProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (ℓA h : Program I ℕ eI NB)
    (ox : Program I (List ℕ) eI nsB) : Program I Macro eI MB :=
  replaceProgram m (consP (copyNodeProgram C (consP ℓA ox)) (singleProgram (cornerAtShoreProgram C s ℓA h h))) (singleProgram (copyNodeProgram C ox))
    (consP ℓA (singleProgram h)) (constant _ _ [])

/-- Running the program `deleteLoopProgram (ofTable T) m s ℓA h ox` on `i` returns `T.deleteLoop (m.run i)
(s.run i) (ℓA.run i) (h.run i) (ox.run i)`. -/
theorem deleteLoopProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓA h : Program I ℕ eI NB) (ox : Program I (List ℕ) eI nsB) (i : I) :
    (deleteLoopProgram (ofTable T) m s ℓA h ox).run i = T.deleteLoop (m.run i) (s.run i) (ℓA.run i) (h.run i) (ox.run i) := by
  simp only [deleteLoopProgram, replaceProgram_run, consP_run, singleProgram_run, copyNodeProgram_run, cornerAtShoreProgram_run, constant_run,
    ReplayTable.deleteLoop]

/-- **The deletion of a lone corner on its own host loop with its COPY node of one leg**
(`ReplayTable.deleteLoneCorner`). -/
def deleteLoneCornerProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ℓA h : Program I ℕ eI NB) : Program I Macro eI MB :=
  replaceProgram m (consP (copyNodeProgram C (singleProgram ℓA)) (singleProgram (cornerAtShoreProgram C s ℓA h h))) (constant _ _ [])
    (consP ℓA (singleProgram h)) (constant _ _ [])

/-- Running the program `deleteLoneCornerProgram (ofTable T) m s ℓA h` on `i` returns `T.deleteLoneCorner
(m.run i) (s.run i) (ℓA.run i) (h.run i)`. -/
theorem deleteLoneCornerProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓA h : Program I ℕ eI NB) (i : I) :
    (deleteLoneCornerProgram (ofTable T) m s ℓA h).run i = T.deleteLoneCorner (m.run i) (s.run i) (ℓA.run i) (h.run i) := by
  simp only [deleteLoneCornerProgram, replaceProgram_run, consP_run, singleProgram_run, copyNodeProgram_run, cornerAtShoreProgram_run, constant_run,
    ReplayTable.deleteLoneCorner]

/-- **The stem of an endpoint of degree two merged into the host identity**: the region of the stem
(`ReplayTable.stemRegion`) merged over its legs, with its host ribbons and its `Y` ribbons identified. -/
def mergeStemProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (r a b : Program I ℕ eI NB)
    (L : Program I (List StripLink) eI linksB) : Program I Macro eI MB :=
  mergeRegionProgram.comp (m.fanout (((regionProgram C).comp (s.fanout (r.fanout (a.fanout (b.fanout L))))).fanout
    ((linkLegsProgram.comp (r.fanout L)).fanout (stemPairsProgram.comp (a.fanout (b.fanout L))))))

/-- Running the stem merge program returns the state with the stem region merged. -/
theorem mergeStemProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (r a b : Program I ℕ eI NB) (L : Program I (List StripLink) eI linksB) (i : I) :
    (mergeStemProgram (ofTable T) m s r a b L).run i = (m.run i).mergeRegion
      (T.stemRegion (s.run i) (r.run i) (a.run i) (b.run i) (L.run i)) (linkLegs (r.run i) (L.run i))
      (stemPairs (a.run i) (b.run i) (L.run i)) := by
  simp [mergeStemProgram, regionOf_ofTable]

/-- **The endpoint whose corner reads the host ribbon it writes, closed** (`ReplayTable.closeLoopSide`): its stem
cleared onto the legs of its grafted decoders, its corner deleted with its COPY leg. -/
def closeLoopSideProgram (C : CoreLabels) (m : Program I Macro eI MB) (t : Program I Bool eI BB)
    (B : Program I SlideSide eI SideB) (a base K e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  let ts := clearChainProgram base K (sdOthersProgram B) (natProgram 0)
  deleteLoopProgram C (clearOptPC C m t (sdNP B) (sideLinkProgram B) ts (sweepNameProgram base K (natProgram 0))
    (chainOutProgram (sweepNameProgram base K (natProgram 0)) ts) e₀) t (sdLP B) a (chainNewsProgram ts)

/-- Running the program `closeLoopSideProgram (ofTable T) m t B a base K e₀` on `i` returns the value of
`T.closeLoopSide` given in the statement. -/
theorem closeLoopSideProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (t : Program I Bool eI BB) (B : Program I SlideSide eI SideB) (a base K e₀ : Program I ℕ eI NB) (i : I) :
    (closeLoopSideProgram (ofTable T) m t B a base K e₀).run i =
      T.closeLoopSide (m.run i) (t.run i) (B.run i).toGraft (a.run i) (base.run i) (K.run i) (e₀.run i) := by
  simp only [closeLoopSideProgram, deleteLoopProgram_run, clearOptPC_run, sideLinkProgram_run, clearChainProgram_run, sweepNameProgram_run,
    natProgram_run, chainOutProgram_run, chainNewsProgram_run, sdNP_run, sdLP_run, sdOthersProgram_run, ReplayTable.closeLoopSide,
    SlideSide.toGraft]

/-- **The face of the black leaf petal closed after the sweep** (`ReplayTable.close2`): the stem at the leaf cleared
onto the legs of the grafted decoders, the stem at the hub onto the other legs there, and the face deleted. -/
def close2Program (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB) (U V : Program I SlideSide eI SideB)
    (uIn w base k e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  let k₁ := addP k (natProgram 1)
  let tsV := clearChainProgram base k (sdOthersProgram V) (natProgram 0)
  let tsU := clearChainProgram base k₁ (consP (sdRP U) (sdOthersProgram U)) (natProgram 0)
  deleteFaceProgram C (clearOptPC C (clearOptPC C m (notP s) (sdNP V) (sideLinkProgram V) tsV (sweepNameProgram base k (natProgram 0))
      (chainOutProgram (sweepNameProgram base k (natProgram 0)) tsV) e₀) s (sdNP U) (sideLinkProgram U) tsU (sweepNameProgram base k₁ (natProgram 0))
      (chainOutProgram (sweepNameProgram base k₁ (natProgram 0)) tsU) e₀)
    (notP s) (sdLP V) (sdLP U) uIn w (chainNewsProgram tsV) (chainNewsProgram tsU)

/-- Running the program `close2Program (ofTable T) m s U V uIn w base k e₀` on `i` returns the value of
`T.close2` given in the statement. -/
theorem close2Program_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) (i : I) :
    (close2Program (ofTable T) m s U V uIn w base k e₀).run i =
      T.close2 (m.run i) (s.run i) (U.run i) (V.run i).toGraft (uIn.run i) (w.run i) (base.run i) (k.run i)
        (e₀.run i) := by
  simp only [close2Program, deleteFaceProgram_run, clearOptPC_run, sideLinkProgram_run, clearChainProgram_run, sweepNameProgram_run, natProgram_run,
    addP_run, chainOutProgram_run, chainNewsProgram_run, consP_run, notP_run, sdNP_run, sdLP_run, sdRP_run, sdOthersProgram_run,
    ReplayTable.close2, SlideSide.toGraft]

/-- **The closing of the black leaf petal without grafts** (`ReplayTable.closeBare`): the endpoint of degree two merged
into the host identity, the stem of the hub cleared onto its other legs and its corner deleted with its COPY leg. -/
def closeBareProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  let ts := clearChainProgram base k (consP (sdRP U) (sdOthersProgram U)) (natProgram 0)
  deleteLoopProgram C (clearOptPC C (mergeStemProgram C m (notP s) (sdNP V) w uIn (sideLinkProgram V)) s (sdNP U) (sideLinkProgram U) ts
    (sweepNameProgram base k (natProgram 0)) (chainOutProgram (sweepNameProgram base k (natProgram 0)) ts) e₀) s (sdLP U) w (chainNewsProgram ts)

/-- Running the program `closeBareProgram (ofTable T) m s U V uIn w base k e₀` on `i` returns the value of
`T.closeBare` given in the statement. -/
theorem closeBareProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) (i : I) :
    (closeBareProgram (ofTable T) m s U V uIn w base k e₀).run i =
      T.closeBare (m.run i) (s.run i) (U.run i) (V.run i).toGraft (uIn.run i) (w.run i) (base.run i) (k.run i)
        (e₀.run i) := by
  simp only [closeBareProgram, deleteLoopProgram_run, clearOptPC_run, mergeStemProgram_run, sideLinkProgram_run, clearChainProgram_run,
    sweepNameProgram_run, natProgram_run, chainOutProgram_run, chainNewsProgram_run, consP_run, notP_run, sdNP_run, sdLP_run, sdRP_run,
    sdOthersProgram_run, ReplayTable.closeBare, SlideSide.toGraft]

/-- **The closing of the digon** (`ReplayTable.closeDigon`), by the endpoints that received grafts. -/
def closeDigonProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) : Program I Macro eI MB :=
  let k₁ := addP k (natProgram 1)
  let tsV := clearChainProgram base k (sdOthersProgram V) (natProgram 0)
  let tsU := clearChainProgram base k₁ (sdOthersProgram U) (natProgram 0)
  let both := deleteFaceProgram C (clearOptPC C (clearOptPC C m (notP s) (sdNP V) (sideLinkProgram V) tsV
      (sweepNameProgram base k (natProgram 0)) (chainOutProgram (sweepNameProgram base k (natProgram 0)) tsV) e₀) s (sdNP U) (sideLinkProgram U) tsU
      (sweepNameProgram base k₁ (natProgram 0)) (chainOutProgram (sweepNameProgram base k₁ (natProgram 0)) tsU) e₀)
    (notP s) (sdLP V) (sdLP U) uIn w (chainNewsProgram tsV) (chainNewsProgram tsU)
  let mV := mergeStemProgram C m (notP s) (sdNP V) w uIn (sideLinkProgram V)
  let mU := mergeStemProgram C m s (sdNP U) uIn w (sideLinkProgram U)
  ifProgram (isNilProgram (sdOthersProgram U))
    (ifProgram (isNilProgram (sdOthersProgram V)) (deleteLoneCornerProgram C (dropChainProgram C mV s (sdNP U) (sideLinkProgram U)) s (sdLP U) w)
      (closeLoopSideProgram C mU (notP s) V uIn base k e₀))
    (ifProgram (isNilProgram (sdOthersProgram V)) (closeLoopSideProgram C mV s U w base k e₀) both)

/-- Running the program `closeDigonProgram (ofTable T) m s U V uIn w base k e₀` on `i` returns the value
of `T.closeDigon` given in the statement. -/
theorem closeDigonProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) (i : I) :
    (closeDigonProgram (ofTable T) m s U V uIn w base k e₀).run i =
      T.closeDigon (m.run i) (s.run i) (U.run i).toGraft (V.run i).toGraft (uIn.run i) (w.run i) (base.run i)
        (k.run i) (e₀.run i) := by
  unfold ReplayTable.closeDigon
  by_cases hU : (U.run i).others = [] <;> by_cases hV : (V.run i).others = [] <;>
  simp only [closeDigonProgram, ifProgram_run, isNilProgram_run, sdOthersProgram_run, hU, hV, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true, SlideSide.toGraft, deleteLoneCornerProgram_run, dropChainProgram_run, mergeStemProgram_run, closeLoopSideProgram_run,
    deleteFaceProgram_run, clearOptPC_run, sideLinkProgram_run, clearChainProgram_run, sweepNameProgram_run, natProgram_run, addP_run,
    chainOutProgram_run, chainNewsProgram_run, notP_run, sdNP_run, sdLP_run, ReplayTable.closeDigonNone, ReplayTable.closeDigonU,
    ReplayTable.closeDigonV, ReplayTable.closeDigonBoth]

/-- **The events of the closing of the digon** (`ReplayTable.closeDigonEvents`). -/
def closeDigonEventsProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) :
    Program I (List WiringEvent) eI (listBitEncoding wiringEventBits) :=
  let tsV := clearChainProgram base k (sdOthersProgram V) (natProgram 0)
  ifProgram (isNilProgram (sdOthersProgram U))
    (ifProgram (isNilProgram (sdOthersProgram V)) (constant _ _ [])
      (clearStepEventsProgram (mergeStemProgram C m s (sdNP U) uIn w (sideLinkProgram U)) base k (sdOthersProgram V) (sideLinkProgram V)))
    (ifProgram (isNilProgram (sdOthersProgram V))
      (clearStepEventsProgram (mergeStemProgram C m (notP s) (sdNP V) w uIn (sideLinkProgram V)) base k (sdOthersProgram U) (sideLinkProgram U))
      (appP (clearStepEventsProgram m base k (sdOthersProgram V) (sideLinkProgram V))
        (clearStepEventsProgram (clearOptPC C m (notP s) (sdNP V) (sideLinkProgram V) tsV (sweepNameProgram base k (natProgram 0))
          (chainOutProgram (sweepNameProgram base k (natProgram 0)) tsV) e₀) base (addP k (natProgram 1)) (sdOthersProgram U) (sideLinkProgram U))))

/-- Running the program `closeDigonEventsProgram (ofTable T) m s U V uIn w base k e₀` on `i` returns the
value of `T.closeDigonEvents` given in the statement. -/
theorem closeDigonEventsProgram_run {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (U V : Program I SlideSide eI SideB) (uIn w base k e₀ : Program I ℕ eI NB) (i : I) :
    (closeDigonEventsProgram (ofTable T) m s U V uIn w base k e₀).run i =
      T.closeDigonEvents (m.run i) (s.run i) (U.run i).toGraft (V.run i).toGraft (uIn.run i) (w.run i) (base.run i)
        (k.run i) (e₀.run i) := by
  unfold ReplayTable.closeDigonEvents
  by_cases hU : (U.run i).others = [] <;> by_cases hV : (V.run i).others = [] <;>
  simp only [closeDigonEventsProgram, ifProgram_run, isNilProgram_run, sdOthersProgram_run, hU, hV, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true, SlideSide.toGraft, constant_run, clearStepEventsProgram_run, mergeStemProgram_run, appP_run,
    clearOptPC_run, sideLinkProgram_run, clearChainProgram_run, sweepNameProgram_run, natProgram_run, addP_run, chainOutProgram_run, notP_run,
    sdNP_run]

end Ctx

end SymPlGH.Record.Direct.CoreProg
