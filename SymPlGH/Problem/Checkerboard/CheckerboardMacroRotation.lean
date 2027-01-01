module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroRimRows
public import SymPlGH.Problem.Numbered.NumberedRotationAlignment
public import Mathlib.Data.List.NodupEquivFin

/-!
# The rotation system read from a placed macro graph

The compact layout names each endpoint twice, in its arc and in the
cyclic row at its site. Agreement of those names gives the typed
rotation system and identifies it with the numeric face-map input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.CheckerboardMacroPlacement

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open SymPlGH.Source
open SymPlGH.Complexity.Structured

def pairEntries {A : Type} (pairs : List (A × A)) : List A :=
  pairs.flatMap fun pair => [pair.1,pair.2]

private theorem pairEntries_length {A : Type} (pairs : List (A × A)) :
    (pairEntries pairs).length = pairs.length * 2 := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    change (pairEntries rest).length + 2 = (rest.length + 1) * 2
    rw [ih]
    omega

private theorem pairEntries_at {A : Type} (pairs : List (A × A)) (i : ℕ) (atHead : Bool) :
    (pairEntries pairs)[i*2+(!atHead).toNat]? =
      pairs[i]?.map (fun pair => if atHead then pair.1 else pair.2) := by
  induction pairs generalizing i with
  | nil => simp [pairEntries]
  | cons pair rest ih =>
    cases i with
    | zero => cases atHead <;> rfl
    | succ i =>
      rw [show (i+1)*2+(!atHead).toNat = (i*2+(!atHead).toNat)+2 by omega]
      exact ih i

/-- The active arc rows in the order used by the numeric map. -/
abbrev liveArcs (layout : CheckerboardMacroPlacement) := checkerboardMacroLiveArcsProgram.run layout

/-- The socket at each dense dart, with the tail of each arc first. -/
def sockets (layout : CheckerboardMacroPlacement) : List CheckerboardMacroSocket :=
  pairEntries (layout.liveArcs.map fun arc => arc.2.1)

/-- The literal cyclic order at a stable site, with tombstones empty. -/
def portsAt (layout : CheckerboardMacroPlacement) (site : ℕ) : List CheckerboardMacroPort :=
  ((layout.1[site]?.getD none).getD (none,[])).2

/-- Each live dart has one socket, and the site's cyclic row contains
exactly the sockets at its incident darts. -/
structure ValidSocketRows (layout : CheckerboardMacroPlacement) : Prop where
  distinct : layout.sockets.Nodup
  rowNodup : ∀ site, (layout.portsAt site).Nodup
  incident : ∀ s : CheckerboardMacroSocket, s ∈ layout.sockets ↔ s.2 ∈ layout.portsAt s.1

variable {layout : CheckerboardMacroPlacement}

/-- The live arcs of a placement, numbered. -/
abbrev DenseArc (layout : CheckerboardMacroPlacement) := Fin layout.liveArcs.length

/-- Tail first, as in `checkerboardMacroRimRowsProgram`. -/
def dartNumber (layout : CheckerboardMacroPlacement) : Dart layout.DenseArc ≃ Fin (layout.liveArcs.length * 2) :=
  ((Equiv.refl layout.DenseArc).prodCongr (Equiv.boolNot.trans finTwoEquiv.symm)).trans finProdFinEquiv

/-- The number of a dart is twice its arc index plus one for the reversed orientation. -/
theorem dartNumber_val (layout : CheckerboardMacroPlacement) (d : Dart layout.DenseArc) :
    (layout.dartNumber d).val = d.1.val * 2 + (!d.2).toNat := by
  rcases d with ⟨e, forward⟩
  cases forward
  · change 1 + 2 * e.val = e.val * 2 + 1
    omega
  · change 0 + 2 * e.val = e.val * 2 + 0
    omega

/-- The stable physical socket of a directed edge occurrence. -/
def dartSocket (layout : CheckerboardMacroPlacement) (d : Dart layout.DenseArc) : CheckerboardMacroSocket :=
  if d.2 then layout.liveArcs[d.1.val].2.1.1 else layout.liveArcs[d.1.val].2.1.2

/-- There are two sockets per live arc. -/
theorem sockets_length (layout : CheckerboardMacroPlacement) :
    layout.sockets.length = layout.liveArcs.length * 2 := by
  simp [sockets, pairEntries_length]

/-- The socket at the number of a dart is the socket of that dart. -/
theorem sockets_atDart (layout : CheckerboardMacroPlacement) (d : Dart layout.DenseArc) :
    layout.sockets[(layout.dartNumber d).val]? = some (layout.dartSocket d) := by
  rw [sockets, dartNumber_val, pairEntries_at, List.getElem?_map, List.getElem?_eq_getElem d.1.isLt]
  rfl

namespace ValidSocketRows

variable (valid : layout.ValidSocketRows)

/-- The darts of the dense arcs are the sockets of the placement. -/
def socketEquiv : Dart layout.DenseArc ≃ {s // s ∈ layout.sockets} :=
  layout.dartNumber.trans ((finCongr layout.sockets_length.symm).trans (valid.distinct.getEquiv _))

/-- The socket equivalence sends a dart to its socket. -/
theorem socketEquiv_val (d : Dart layout.DenseArc) :
    (valid.socketEquiv d).val = layout.dartSocket d := by
  have h := layout.sockets_atDart d
  rw [List.getElem?_eq_getElem (by rw [sockets_length]; exact (layout.dartNumber d).isLt)] at h
  exact Option.some.inj h

include valid in
theorem socketSite_lt (d : Dart layout.DenseArc) : (layout.dartSocket d).1 < layout.1.length := by
  have member := (valid.socketEquiv d).property
  rw [socketEquiv_val] at member
  have atSite := (valid.incident _).mp member
  by_contra outside
  rw [portsAt, List.getElem?_eq_none (by omega)] at atSite
  exact List.not_mem_nil atSite

/-- Use stable site numbers as vertices, including isolated rows. -/
def graph : MultiGraph (Fin layout.1.length) layout.DenseArc where
  src e := ⟨(layout.dartSocket (e,true)).1, valid.socketSite_lt (e,true)⟩
  dst e := ⟨(layout.dartSocket (e,false)).1, valid.socketSite_lt (e,false)⟩

/-- The host of each dart of the macro graph is its socket vertex. -/
theorem graph_host (d : Dart layout.DenseArc) :
    ((valid.graph.dartPair d).1).val = (layout.dartSocket d).1 := by
  rcases d with ⟨e, forward⟩
  cases forward <;> rfl

def rowDart (site : ℕ) (port : {p // p ∈ layout.portsAt site}) : Dart layout.DenseArc :=
  valid.socketEquiv.symm ⟨(site,port.val),(valid.incident _).mpr port.property⟩

theorem rowDart_socket (site : ℕ) (port : {p // p ∈ layout.portsAt site}) :
    layout.dartSocket (valid.rowDart site port) = (site,port.val) := by
  rw [← valid.socketEquiv_val, rowDart, Equiv.apply_symm_apply]

/-- The two incidence reads determine the same typed cyclic star. -/
def rotationRows : RotationRows valid.graph where
  row site := (layout.portsAt site.val).attach.map (valid.rowDart site.val)
  nodup site := (valid.rowNodup site.val).attach.map (fun p q equal =>
    Subtype.ext (congrArg Prod.snd ((valid.rowDart_socket site.val p).symm.trans
      ((congrArg layout.dartSocket equal).trans (valid.rowDart_socket site.val q)))))
  mem site d := by
    rw [List.mem_map]
    constructor
    · rintro ⟨port,_,rfl⟩
      apply Fin.ext
      rw [valid.graph_host,valid.rowDart_socket]
    · intro host
      have atSite : (layout.dartSocket d).1 = site.val := (valid.graph_host d).symm.trans (congrArg Fin.val host)
      have atPort : (layout.dartSocket d).2 ∈ layout.portsAt site.val := by
        rw [← atSite]
        exact (valid.incident _).mp (List.mem_iff_getElem?.mpr ⟨_, layout.sockets_atDart d⟩)
      refine ⟨⟨_,atPort⟩,List.mem_attach ..,?_⟩
      apply valid.socketEquiv.injective
      rw [rowDart, Equiv.apply_symm_apply]
      apply Subtype.ext
      rw [valid.socketEquiv_val]
      exact Prod.ext atSite.symm rfl

end ValidSocketRows
end SymPlGH.Record.CheckerboardMacroPlacement
