module

public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.BundleStep
public import SymPlGH.Even.Direct.Widget
public import SymPlGH.Even.Direct.PassWell

/-!
# The white-bigon identity on a whole drawing

See Theorem 14.10. After the clearing Theorem 14.10 the two host
cycles of the white bigon read `P (lx₁; a → h₁) Q (ly₁; h₁ → b)` in `F₁` and
`Q (ly₂; c → h₂) P (lx₂; h₂ → d)` in `F₂`, `P` the corners at `x` and `Q` those at `y`. The rest of
the drawing (everything but these four corners) is a function `G` of the colours of the eight
boundary ribbons. The proof of Theorem 14.10 uses `G` through one property only: `G` vanishes unless the
two `P` legs carry one colour and the two `Q` legs carry one colour (the column property: the root
trees, the strips on the stems and the natural old interior of the disk give `[z = z'][w = w']`).
On the diagonal the four corners are `q⁻¹` times the merged corners `P (a → d)`, `Q (c → b)`:
`(P_z Q_w)_{ab} (Q_w P_z)_{cd} = |U_{zw}|² (P_z)_{ad} (Q_w)_{cb}`.

The writer `ReplayTable.whiteBigonGlue` replaces the four corners by the merged corners on two new
legs `gx`, `gy`, each joined to the two old legs of its vertex by a COPY node, and deletes the two
inner host ribbons; `macroDenote_whiteBigonGlue` gives the ratio `q⁻¹` from the column property of
the rest, stated as `ReplayTable.BigonColumn`.

* `WhiteBigonNames.corners`, `WhiteBigonNames.glued`, `WhiteBigonNames.boundary`.
* `ReplayTable.BigonColumn`, `ReplayTable.whiteBigonGlue`.
* `ReplayTable.macroDenote_whiteBigonGlue`, `ReplayTable.wellFormed_whiteBigonGlue`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace WhiteBigonNames

variable (L : PhysicalLabels) (n : WhiteBigonNames)

/-- The four corners of the two host cycles of a white bigon. -/
def corners : List MacroVertex :=
  [cornerNode L.cornerP n.lx₁ n.a n.h₁,cornerNode L.cornerQ n.ly₁ n.h₁ n.b,
    cornerNode L.cornerQ n.ly₂ n.c n.h₂,cornerNode L.cornerP n.lx₂ n.h₂ n.d]

/-- The merged corners on the new legs `gx`, `gy` and the two COPY nodes joining them to the old
legs. -/
def glued (gx gy : ℕ) : List MacroVertex :=
  [cornerNode L.cornerP gx n.a n.d,cornerNode L.cornerQ gy n.c n.b,copyNode L [gx,n.lx₁,n.lx₂],
    copyNode L [gy,n.ly₁,n.ly₂]]

/-- The eight boundary ribbons of the four corners. -/
def boundary : List ℕ := [n.lx₁,n.lx₂,n.ly₁,n.ly₂,n.a,n.b,n.c,n.d]

/-- The two inner host ribbons. -/
def inner : List ℕ := [n.h₁,n.h₂]

end WhiteBigonNames

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The data of a white bigon on a drawing: the four corners are nodes, the two inner host ribbons are
distinct and differ from the eight boundary ribbons (two of these may coincide: a black face of the bigon
that has no other corner and no fringe leaf closes on itself), the new legs are not ribbons, and the ribbons carry their one-letter words. -/
structure BigonOn (n : WhiteBigonNames) (gx gy : ℕ) (m : Macro) : Prop where
  wf : m.WellFormed
  present : ∀ v ∈ n.corners T.L, v ∈ m.2.2
  hh : n.h₁ ≠ n.h₂
  apart : ∀ e ∈ n.boundary, e ≠ n.h₁ ∧ e ≠ n.h₂
  gxOut : gx ∉ m.ribbonNames
  gyOut : gy ∉ m.ribbonNames
  gxy : gx ≠ gy
  wx₁ : macroWord m n.lx₁ = [(T.L.strand false,false)]
  wx₂ : macroWord m n.lx₂ = [(T.L.strand false,false)]
  wy₁ : macroWord m n.ly₁ = [(T.L.strand true,false)]
  wy₂ : macroWord m n.ly₂ = [(T.L.strand true,false)]
  wh₁ : macroWord m n.h₁ = [(T.L.host,false)]
  wh₂ : macroWord m n.h₂ = [(T.L.host,false)]
  wa : macroWord m n.a = [(T.L.host,false)]
  wb : macroWord m n.b = [(T.L.host,false)]
  wc : macroWord m n.c = [(T.L.host,false)]
  wd : macroWord m n.d = [(T.L.host,false)]

variable {T}

/-- The corners of a bigon on a drawing have no repeats. -/
theorem BigonOn.cornersNodup {n : WhiteBigonNames} {gx gy : ℕ} {m : Macro} (h : T.BigonOn n gx gy m) :
    (n.corners T.L).Nodup := by
  have PQ := T.distinct.PQ
  have dh := (h.apart n.d (by simp [WhiteBigonNames.boundary])).1
  have ch := (h.apart n.c (by simp [WhiteBigonNames.boundary])).1
  simp only [WhiteBigonNames.corners,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true]
  and_intros
  all_goals
    intro e
    simp only [cornerNode,Prod.mk.injEq,Sum.inl.injEq,List.cons.injEq,and_true] at e
  all_goals
    first | exact PQ e.1 | exact PQ e.1.symm | exact dh e.2.2.2.symm | exact ch e.2.2.1.symm

/-- The boundary and inner names of a bigon on a drawing are ribbon names of the drawing. -/
theorem BigonOn.names {n : WhiteBigonNames} {gx gy : ℕ} {m : Macro} (h : T.BigonOn n gx gy m) :
    ∀ e ∈ n.boundary ++ n.inner, e ∈ m.ribbonNames := by
  intro e he
  have port : ∀ v ∈ n.corners T.L, ∀ p ∈ v.2, p.1 ∈ m.ribbonNames := fun v hv p hp => h.wf.ports v (h.present v hv) p hp
  simp only [WhiteBigonNames.boundary,WhiteBigonNames.inner,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at he
  have c₁ := port _ (by simp [WhiteBigonNames.corners] : cornerNode T.L.cornerP n.lx₁ n.a n.h₁ ∈ n.corners T.L)
  have c₂ := port _ (by simp [WhiteBigonNames.corners] : cornerNode T.L.cornerQ n.ly₁ n.h₁ n.b ∈ n.corners T.L)
  have c₃ := port _ (by simp [WhiteBigonNames.corners] : cornerNode T.L.cornerQ n.ly₂ n.c n.h₂ ∈ n.corners T.L)
  have c₄ := port _ (by simp [WhiteBigonNames.corners] : cornerNode T.L.cornerP n.lx₂ n.h₂ n.d ∈ n.corners T.L)
  simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at c₁ c₂ c₃ c₄
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [c₁.1,c₄.1,c₂.1,c₃.1,c₁.2.1,c₂.2.2,c₃.2.1,c₄.2.2,c₁.2.2,c₃.2.2]

end ReplayTable

end SymPlGH.Record.Direct
