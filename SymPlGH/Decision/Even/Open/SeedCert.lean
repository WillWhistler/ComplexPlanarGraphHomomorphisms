module

public import SymPlGH.Decision.Even.Open.SeedCoords
public import SymPlGH.Decision.Even.Open.KitCert
public import SymPlGH.Decision.Even.CertCpnComp

/-!
# The entrance coupons of a certificate

Section 42, the boxes of the certificate (the initial old states `J_j` on `W_j W_1^∨ W_{p(j)}^∨`,
`B_{f,j}` on `W_j^∨ Z_{f,j}`, `E` on `W_{R,1} W_{L,1}`, with their equations). At a passing
certificate the strings, class
vectors, gauges, junctions and edge coupon of its roles are entrance coupons at its kit (`entKitOf`) with the
equations (A) (`entKitOf_laws`), and every listed vertex coupon is a vertex coupon at the kit (`vcpOf`) with its
equation, a listed decoder of its shore and an invertible constant (`vcpOf_law`, `vcpOf_dec`, `vcpOf_const`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open scoped BigOperators

/-- **The entrance coupons of a certificate** at its kit: the strings, class vectors and gauges of the entrance
roles, the junctions and the edge coupon of the coupon roles, each read on the flat index of its assignment. -/
def entKitOf (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) (E : Cert.EntRoles)
    (C : Cert.CpnRoles) : EntKit (kitOf s lay A R) where
  N := lay.N
  str sh j := (E.str sh j).1
  cls sh j y x := (evenAug s lay).mat A (E.str sh j).2.1 (Cert.flatOf (Cert.dimsOf R.dim (E.str sh j).1) y) x
  gauge sh x := (evenAug s lay).mat A (E.gauge sh) x 0
  jn sh j l := (evenAug s lay).mat A (C.jn sh j).2.1 (Cert.flatOf (Cert.dimsOf R.dim (C.jn sh j).1) l) 0
  edge w := (evenAug s lay).mat A E.edge
    (Cert.flatOf (Cert.dimsOf R.dim ((E.str true 1).1 ++ (E.str false 1).1)) w) 0
  econst := (evenAug s lay).mat A E.econst 0 0

/-- **The vertex coupon of a listed normalized state**: its grade, its decoder, its column, its constant, and the
replicated field of its pair read through the slot `Z` of `ζ`. -/
def vcpOf (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) (E : Cert.EntRoles) (d : CycCode)
    (sh : Bool) (vr : Cert.VnRole) : VCoupon where
  grade := vr.2.2.1
  dec := vr.2.1
  B l := (evenAug s lay).mat A vr.1.2.1 (Cert.flatOf (Cert.dimsOf R.dim vr.1.1) l) 0
  const := (evenAug s lay).mat A vr.2.2.2.1 0 0
  field a := (Cert.replicaPat d.2.2.1 ((Cert.shorePairs d sh).getD vr.2.2.2.2.2 (0, [])).2 a).elim 0
    fun e => (evenAug s lay).mat A E.zslot 0 0 ^ e

variable {c : SheetCode} {d : CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- A passing certificate passes the identities of the banks and the coupons. -/
theorem evenValid_moreT_of_moreQ' {cc : Option CycCode} (hv : Cert.evenValid Cert.moreQ c cc s = true) :
    Cert.evenValid Cert.moreT c cc s = true :=
  Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV
    (Cert.evenValid_moreV_of_moreP (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv))))

/-- **The coupon roles of a passing certificate are well formed.** -/
theorem cpnOK_of_moreQ (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hex : (evenAug s (Cert.layOf s)).Extra A) :
    Cert.cpnOK s (Cert.layOf s) (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s) d = true := by
  have hm := Cert.evenValid_more (evenValid_moreT_of_moreQ' hv)
  have hx : ∀ e ∈ s.extra, Cert.PairAt ((evenAug s (Cert.layOf s)).mat A) (evenAug s (Cert.layOf s)).rows
      (evenAug s (Cert.layOf s)).cols e := fun e he =>
    hex e (by rw [Cert.evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_contra hok
  have hb : Cert.badId ∈ s.extra := hm Cert.badId (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (by simp [Cert.cpnOf, hok]))))
  obtain ⟨r, c', F, G, h1, -⟩ := hx Cert.badId hb
  simp [Cert.badId, mres, mstep] at h1

/-- The flat indices of an assignment of two words. -/
theorem flat_append_words {dim : ℕ → ℕ} {U V : Word} {a b : List ℕ} (ha : Valid dim U a) :
    Cert.flatOf (Cert.dimsOf dim (U ++ V)) (a ++ b) =
      Cert.flatOf (Cert.dimsOf dim U) a * (Cert.dimsOf dim V).prod + Cert.flatOf (Cert.dimsOf dim V) b := by
  rw [Cert.dimsOf_append, Cert.flatOf_append _ _ _ _ (Cert.length_of_valid ha)]

/-- A sum over the assignments of two words of a function of their flat indices. -/
theorem sumOver_two_flat (dim : ℕ → ℕ) (U V : Word) (g : ℕ → ℕ → ℂ) :
    sumOver dim (U ++ V) (fun w => g (Cert.flatOf (Cert.dimsOf dim U) (w.take U.length))
      (Cert.flatOf (Cert.dimsOf dim V) (w.drop U.length))) =
    ∑ a ∈ Finset.range (Cert.dimsOf dim U).prod, ∑ b ∈ Finset.range (Cert.dimsOf dim V).prod, g a b := by
  rw [SymPlGH.Record.Direct.sumOver_append_words,
    ← Cert.sumOver_eq_flat dim (fun a => ∑ b ∈ Finset.range (Cert.dimsOf dim V).prod, g a b) U]
  refine SymPlGH.Record.Direct.sumOver_congr dim U fun a ha => ?_
  have hla : a.length = U.length := ha.length_eq.symm
  rw [← Cert.sumOver_eq_flat dim (g (Cert.flatOf (Cert.dimsOf dim U) a)) V]
  refine SymPlGH.Record.Direct.sumOver_congr dim V fun b _ => ?_
  rw [List.take_left' hla, List.drop_left' hla]

/-- A sum over the assignments of two words of a product reading the two flat indices and the flat index of the
pair. -/
theorem sumOver_pair_flat (dim : ℕ → ℕ) (U V : Word) (gU gV gE : ℕ → ℂ) :
    sumOver dim (U ++ V) (fun w => gU (Cert.flatOf (Cert.dimsOf dim U) (w.take U.length)) *
      gV (Cert.flatOf (Cert.dimsOf dim V) (w.drop U.length)) * gE (Cert.flatOf (Cert.dimsOf dim (U ++ V)) w)) =
    ∑ a ∈ Finset.range (Cert.dimsOf dim U).prod, ∑ b ∈ Finset.range (Cert.dimsOf dim V).prod,
      gU a * gV b * gE (a * (Cert.dimsOf dim V).prod + b) := by
  refine Eq.trans (SymPlGH.Record.Direct.sumOver_congr dim (U ++ V) fun w hw => ?_)
    (sumOver_two_flat dim U V fun a b => gU a * gV b * gE (a * (Cert.dimsOf dim V).prod + b))
  have hU := valid_take_append hw
  conv_lhs => rw [← List.take_append_drop U.length w, flat_append_words hU, List.take_append_drop]

/-- **The equations (A) of the entrance coupons of a passing certificate** (Theorem 42.1, test 1). -/
theorem entKitOf_laws (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hl : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) :
    (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).Laws
      (List.range (Cert.rolesOf s).letters.length) := by
  have hvT := evenValid_moreT_of_moreQ' hv
  have hE := Cert.entLaws_of_moreT hvT hl hex
  have hC := Cert.cpnLaws_of_moreT hvT hl hex
  have hok := cpnOK_of_moreQ hv hex
  have hent := (Cert.cpnOK_parts hok).1
  have hstr := Cert.str_facts hl hent
  refine ⟨hE.npos, fun sh j h1 hj x hx => ?_, fun sh x hx => hE.gauge sh x hx, ?_, ?_, ?_⟩
  · exact List.mem_range.mpr (((hstr sh).2 _ (Cert.str_mem_grade (hstr sh).1 h1 hj)).1 x hx)
  · intro sh j h1 hj k i hk hi y' hy'
    exact hE.matched sh _ (Cert.str_mem_grade (hstr sh).1 h1 hj) i hi k hk y' hy'
  · intro sh j h1 hj x hx w y'' hw hy
    exact hC.jn sh j h1 hj x hx w y'' hw hy
  · intro x y hx hy
    have hx' : x < (Cert.layOf s).P := hx
    have hy' : y < (Cert.layOf s).P := hy
    have e := hE.edge x hx' y hy'
    have hH : natEntry (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).H x y =
        (evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot x y := by
      show natEntry (Cert.hadOf (Cert.layOf s).P ((evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot)) x y = _
      simp [natEntry, hx', hy', Cert.hadOf]
    have hs : sumOver (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).dim
        ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).str true 1 ++
          (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).str false 1)
        (fun w => (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).cls true 1
            (w.take ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s)
              (Cert.cpnRolesOf s)).str true 1).length) y *
          (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).cls false 1
            (w.drop ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s)
              (Cert.cpnRolesOf s)).str true 1).length) x *
          (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).edge w) =
        ∑ a ∈ Finset.range (Cert.strDim (Cert.rolesOf s) ((Cert.entRolesOf s).str true 1)),
          ∑ b ∈ Finset.range (Cert.strDim (Cert.rolesOf s) ((Cert.entRolesOf s).str false 1)),
            (evenAug s (Cert.layOf s)).mat A ((Cert.entRolesOf s).str true 1).2.1 a y *
              (evenAug s (Cert.layOf s)).mat A ((Cert.entRolesOf s).str false 1).2.1 b x *
            (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).edge
              (a * Cert.strDim (Cert.rolesOf s) ((Cert.entRolesOf s).str false 1) + b) 0 := by
      simp only [entKitOf, kitOf]
      exact sumOver_pair_flat _ _ _ (fun a => (evenAug s (Cert.layOf s)).mat A ((Cert.entRolesOf s).str true 1).2.1 a y)
        (fun b => (evenAug s (Cert.layOf s)).mat A ((Cert.entRolesOf s).str false 1).2.1 b x)
        (fun c => (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).edge c 0)
    rw [hH, hs]
    exact e

/-- Every vertex coupon role of a shore is the entry at some in-range position. -/
theorem vcp_mem {sh : Bool} {vr : Cert.VnRole} (hvr : vr ∈ (Cert.cpnRolesOf s).vns sh) :
    ∃ n < ((Cert.cpnRolesOf s).vns sh).length, ((Cert.cpnRolesOf s).vns sh).getD n default = vr := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hvr
  exact ⟨n, hn, by rw [List.getD_eq_getElem]⟩

/-- **The decoder of a listed vertex coupon is a decoder of its shore.** -/
theorem vcpOf_dec (hv : Cert.evenValid Cert.moreQ c (some d) s = true) (hex : (evenAug s (Cert.layOf s)).Extra A)
    {sh : Bool} {vr : Cert.VnRole} (hvr : vr ∈ (Cert.cpnRolesOf s).vns sh) :
    vr.2.1 ∈ decsOf (Cert.rolesOf s) sh := by
  have hok := cpnOK_of_moreQ hv hex
  obtain ⟨n, hn, rfl⟩ := vcp_mem hvr
  have h := ((Cert.cpnOK_parts hok).2.1 sh).2.2.2.2 n hn
  simp only [Cert.vnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsh⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [decsOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hdi, hsh⟩

/-- **The constant of a listed vertex coupon is invertible.** -/
theorem vcpOf_const (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hl : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    {sh : Bool} {vr : Cert.VnRole} (hvr : vr ∈ (Cert.cpnRolesOf s).vns sh) :
    (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d sh vr).const ≠ 0 := by
  have hC := Cert.cpnLaws_of_moreT (evenValid_moreT_of_moreQ' hv) hl hex
  obtain ⟨n, hn, rfl⟩ := vcp_mem hvr
  exact left_ne_zero_of_mul_eq_one (hC.vnShape sh n hn).2.2.2.2

/-- **The equation of a listed vertex coupon** (Section 42, `(1 ⊗ d_x) B_{f,j} = f(x) v_{j,x}`): its
decoder at the colour `x` leaves its constant, the replicated field of its pair and the gauge of its grade at `x`
times the class vector of its grade. -/
theorem vcpOf_law (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hl : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    {sh : Bool} {vr : Cert.VnRole} (hvr : vr ∈ (Cert.cpnRolesOf s).vns sh) :
    (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d sh vr).Law
      (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)) sh := by
  have hC := Cert.cpnLaws_of_moreT (evenValid_moreT_of_moreQ' hv) hl hex
  have hd := vcpOf_dec hv hex hvr
  obtain ⟨n, hn, rfl⟩ := vcp_mem hvr
  obtain ⟨-, hg1, hgN, -, -⟩ := hC.vnShape sh n hn
  refine ⟨hg1, hgN, fun x hx t ht => ?_⟩
  show sumOver (Cert.rolesOf s).dim (((Cert.rolesOf s).decoders.getD
      (((Cert.cpnRolesOf s).vns sh).getD n default).2.1 default).2.2.1) (fun z =>
        (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d sh
          (((Cert.cpnRolesOf s).vns sh).getD n default)).B (t.reverse ++ z) *
        (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).decEntry sh
          (((Cert.cpnRolesOf s).vns sh).getD n default).2.1 x z) = _
  rw [decEntry_of_mem hd]
  refine (hC.vn sh n hn x hx t ht).trans ?_
  simp only [vcpOf, entKitOf]
  cases Cert.replicaPat d.2.2.1 ((Cert.shorePairs d sh).getD
    (((Cert.cpnRolesOf s).vns sh).getD n default).2.2.2.2.2 (0, [])).2 x <;> simp only [Option.elim] <;> ring

end SymPlGH.Decision.Even.Open
