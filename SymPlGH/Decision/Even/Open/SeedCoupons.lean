module

public import SymPlGH.Decision.Even.Open.SeedCert
public import SymPlGH.Decision.Even.Open.EmissionCert
public import SymPlGH.Decision.Even.Open.PlaneCert

/-!
# The entrance coupons are region maps

Section 42 (the initial old coupons are the boxes `J_j, B_{f,j}, E`; for an initial state one may equally
supply its expansion directly with natural allowed bodies, which implies allowedness by composition; all
elementary and initial old maps and the other decomposition comparisons are required to belong after encoding,
and membership is called allowed), with the completions on a finite generating family of Section
42. A coupon of a passing certificate is a state in normal form
`Σ_ν J_ν (ω_{B,ν} ⊗ ω_{A,ν})`: its maps `J_ν` are listed generators natural for both strands and its vacua are vacua of
currents of the banks (`coupon_isNF`). A state in normal form is the reading of a generated state (`genState_of_isNF`):
every term composes the generated vacua of its currents with its generated map, and a sum of generated maps is
generated (`rGenMap_add`, `rGenMap_listSum`). So the junctions, the vertex coupons and the edge coupon of the entrance
are region maps of the certificate (`couponsPlane_cert`); without remainders every state on the empty word is a
generated scalar (`couponsPlane_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-! ### Sums of generated maps -/

section Sums

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} {r : FlatCat d} {ℓ : Letter → Λ ⊕ κ} {dim : ℕ → ℕ}
  {G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
    Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y)}

/-- **A sum of generated maps is generated.** -/
theorem rGenMap_add {X Y : Word} {f g : List ℕ → List ℕ → ℂ} (hf : RGenMap R D d r ℓ dim G X Y f)
    (hg : RGenMap R D d r ℓ dim G X Y g) : RGenMap R D d r ℓ dim G X Y fun y x => f y x + g y x := by
  obtain ⟨F, hF, vF⟩ := hf
  obtain ⟨G', hG', vG⟩ := hg
  refine ⟨F + G', Spaces.Words.Generated.add hF hG', fun y x hy hx => ?_⟩
  show f y x + g y x = _
  rw [vF y x hy hx, vG y x hy hx]
  unfold rv
  rw [FlatCat.read_add]
  rfl

/-- A list sum of region maps is a region map. -/
theorem rGenMap_listSum {ι : Type} {X Y : Word} (f : ι → List ℕ → List ℕ → ℂ) : ∀ l : List ι,
    (∀ i ∈ l, RGenMap R D d r ℓ dim G X Y (f i)) →
      RGenMap R D d r ℓ dim G X Y fun y x => (l.map fun i => f i y x).sum
  | [], _ => ⟨0, Spaces.Words.Generated.zero, fun y x _ _ => by simp [rv, FlatCat.read_zero]⟩
  | i :: l, h => by
      have := rGenMap_add (h i List.mem_cons_self) (rGenMap_listSum f l fun j hj => h j (List.mem_cons_of_mem _ hj))
      simpa only [List.map_cons, List.sum_cons] using this

end Sums

/-! ### Coupons in normal form -/

section Coupons

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {R : Cert.EvenRoles} {Q : Cert.PRoles} {B : Cert.BankRoles}
  (remF : Letter → (evenAug s lay).Rem)

section NF

variable (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
  (hlt : ∀ a : Letter, a.1 < R.letters.length → Q.rem a < s.nrem)
  (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
  (hD : Dt.Matches) (hl : M.ListedChecksAt Dt) (ht : Cert.TrivFlat M.r) (hn : s.nsym = 0) (hk : s.kdim = 1)
include hrem hlt hdim hD hl ht hn hk

/-- **A coupon in normal form** (for Theorem 42.1): a coupon whose column is the sum over its listed
terms `J (ω_B ⊗ ω_A)`,
whose vacua are vacua of currents of the banks and whose maps are listed generators natural for both strands, has the
normal form at the certificate. -/
theorem coupon_isNF (hnd : (B.curs.map fun m => m.2.1).Nodup) (cp : Cert.NFCoupon)
    (hdec : ∀ a < Cert.wdim R cp.1, (evenAug s lay).mat A cp.2.1 a 0 =
      (cp.2.2.map fun t => ∑ c ∈ range (Cert.vacDim R.dim t.2.1 * Cert.vacDim R.dim t.2.2),
        (evenAug s lay).mat A t.1 a c * fkron (Cert.vacDim R.dim t.2.1) 1 (Cert.vacDim R.dim t.2.2) 1
          (Cert.vacM ((evenAug s lay).mat A) t.2.1) (Cert.vacM ((evenAug s lay).mat A) t.2.2) c 0).sum)
    (hvac : ∀ t ∈ cp.2.2,
      (∀ b, t.2.1 = some b → ∃ m ∈ B.curs, m.1 = true ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2) ∧
      (∀ b, t.2.2 = some b → ∃ m ∈ B.curs, m.1 = false ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2))
    (hcat : ∀ t ∈ cp.2.2, (Cert.remCodes Q (Cert.termWord t), Cert.remCodes Q cp.1, t.1) ∈ s.catGens)
    (hnat : ∀ t ∈ cp.2.2, ∀ sh, IsNaturalMap R.dim lay.P (Cert.passR s lay A R sh) (Cert.termWord t) cp.1
      (fun y x => (evenAug s lay).mat A t.1 (Cert.flatOf (Cert.dimsOf R.dim cp.1) y)
        (Cert.flatOf (Cert.dimsOf R.dim (Cert.termWord t)) x))) :
    (certData lay M Dt R B remF).IsNF cp.1
      (fun w => (evenAug s lay).mat A cp.2.1 (Cert.flatOf (Cert.dimsOf R.dim cp.1) w) 0) := by
  refine ⟨cp.2.2.map (nfOfTerm ((evenAug s lay).mat A) R.dim cp.1), fun y hy => ?_, fun τ hτ => ?_⟩
  · have hfy : Cert.flatOf (Cert.dimsOf R.dim cp.1) y < Cert.wdim R cp.1 := by
      rw [show Cert.wdim R cp.1 = (Cert.dimsOf R.dim cp.1).prod from rfl, nfProd_dimsOf, nfFlatOf_eq_wordNum]
      exact nfWordNum_lt hy
    show (evenAug s lay).mat A cp.2.1 (Cert.flatOf (Cert.dimsOf R.dim cp.1) y) 0 = _
    rw [hdec _ hfy, List.map_map]
    congr 1
    refine List.map_congr_left fun t htg => ?_
    obtain ⟨hvB, hvA⟩ := hvac t htg
    simp only [Function.comp_apply, NFTerm.state, nfOfTerm_word]
    rcases t with ⟨J, _ | ⟨bB, sB⟩, _ | ⟨bA, sA⟩⟩
    · simp [Cert.termWord, Cert.vacWord, Cert.vacDim, Cert.vacM, sumOver, vacProd, nfOfTerm, Cert.flatOf, fkron, fid]
    · obtain ⟨m, hm, -, hm2, hm3⟩ := hvA _ rfl
      simp only [Cert.termWord, Cert.vacWord, Option.elim, List.nil_append, Cert.vacDim, one_mul]
      rw [sumOver_single]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [nfOfTerm, vacProd, mul_one, Cert.vacM, Option.elim]
      rw [show Cert.termWord (J, none, some (bA, sA)) = [bA] from rfl, flatOf_single,
        certVac_eq hnd _ hm (bL := bA) (bs := sA) hm2 hm3, fkron_fid1_left _ (by simpa using hc) Nat.one_pos]
    · obtain ⟨m, hm, -, hm2, hm3⟩ := hvB _ rfl
      simp only [Cert.termWord, Cert.vacWord, Option.elim, List.append_nil, Cert.vacDim, mul_one]
      rw [sumOver_single]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [nfOfTerm, vacProd, mul_one, Cert.vacM, Option.elim]
      rw [show Cert.termWord (J, some (bB, sB), none) = [bB] from rfl, flatOf_single,
        certVac_eq hnd _ hm (bL := bB) (bs := sB) hm2 hm3, fkron_fid1_right _ (by simpa using hc) Nat.one_pos]
    · obtain ⟨m, hm, -, hm2, hm3⟩ := hvB _ rfl
      obtain ⟨m', hm', -, hm2', hm3'⟩ := hvA _ rfl
      simp only [Cert.termWord, Cert.vacWord, Option.elim, List.singleton_append, Cert.vacDim]
      rw [sumOver_pair, SymPlGH.Decision.Compile.sum_range_mul]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun c' hc' => ?_
      simp only [nfOfTerm, vacProd, mul_one, Cert.vacM, Option.elim]
      rw [show Cert.termWord (J, some (bB, sB), some (bA, sA)) = [bB, bA] from rfl, flatOf_pair,
        certVac_eq hnd _ hm (bL := bB) (bs := sB) hm2 hm3, certVac_eq hnd _ hm' (bL := bA) (bs := sA) hm2' hm3',
        nfFkron_col_one _ _ (mem_range.1 hc) (mem_range.1 hc') Nat.one_pos]
  · obtain ⟨t, htg, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨hvB, hvA⟩ := hvac t htg
    refine ⟨fun Mℓ hM => ?_, fun Mℓ hM => ?_, ?_, fun sh => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hM
      obtain ⟨m, hm, h1, h2, -⟩ := hvB b hb
      exact ⟨m, hm, h1, h2⟩
    · obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hM
      obtain ⟨m, hm, h1, h2, -⟩ := hvA b hb
      exact ⟨m, hm, h1, h2⟩
    · rw [show (nfOfTerm ((evenAug s lay).mat A) R.dim cp.1 t).word = Cert.termWord t from nfOfTerm_word _ _ _ t]
      exact rGenMap_of_catGens remF hrem hlt hdim hD hl ht hn hk (hcat t htg)
    · rw [show (nfOfTerm ((evenAug s lay).mat A) R.dim cp.1 t).word = Cert.termWord t from nfOfTerm_word _ _ _ t]
      exact hnat t htg sh

/-- **The vacuum of a current is generated** (`OGLaws.vac`). -/
theorem vac_genMap {C : Cert.CpnRoles} {Gr : Cert.GRoles} (hOG : Cert.OGLaws s lay R Q B C Gr A)
    (hnd : (B.curs.map fun m => m.2.1).Nodup) (sh : Bool) (M' : Letter) (hM : certBank B sh M') :
    (certData lay M Dt R B remF).GenMap [] [M']
      (fun y _ => vacProd (certVac B ((evenAug s lay).mat A)) [M'] y) := by
  obtain ⟨m, hm, -, rfl⟩ := hM
  refine RGenMap.congr (rGenMap_of_catGens remF hrem hlt hdim hD hl ht hn hk (X := []) (Y := Cert.curWord m)
    (hOG.vac m hm)) fun y x hy hx => ?_
  obtain rfl := valid_nil hx
  obtain ⟨a, rfl, -⟩ := valid_single hy
  show (evenAug s lay).mat A m.2.2.1 (Cert.flatOf (Cert.dimsOf R.dim [m.2.1]) [a])
      (Cert.flatOf (Cert.dimsOf R.dim []) []) = certVac B ((evenAug s lay).mat A) m.2.1 a * 1
  rw [flatOf_nil, flatOf_single, mul_one, certVac_of_mem hnd _ hm a]

end NF

/-- **A state in normal form is the reading of a generated state** (Lemma 14.20, read backwards): every term
composes the generated vacua of its currents with its generated map, and the terms add up. -/
theorem genState_of_isNF {letters : List ℕ} (L : NFLaws (certData lay M Dt R B remF) letters)
    (hvac : ∀ sh M', certBank B sh M' → (certData lay M Dt R B remF).GenMap [] [M']
      (fun y _ => vacProd (certVac B ((evenAug s lay).mat A)) [M'] y))
    {W : Word} {t : List ℕ → ℂ} (h : (certData lay M Dt R B remF).IsNF W t) :
    GenState M.R M.D M.r (fun a => .inr (remF a)) R.dim Dt.G W t := by
  obtain ⟨terms, hts, hterms⟩ := h
  -- the vacua of a word of currents
  have hvw : ∀ Vs : List Letter, (∀ M' ∈ Vs, ∃ sh, certBank B sh M') →
      (certData lay M Dt R B remF).GenMap [] Vs
        (fun y _ => vacProd (certVac B ((evenAug s lay).mat A)) Vs y) := by
    intro Vs
    induction Vs with
    | nil =>
        intro _
        refine L.gen_congr (L.gen_id []) fun y x hy hx => ?_
        obtain rfl := valid_nil hy
        obtain rfl := valid_nil hx
        simp [vacProd]
    | cons M' Vs ih =>
        intro hV
        obtain ⟨sh, hsh⟩ := hV M' List.mem_cons_self
        have h₁ := hvac sh M' hsh
        have h₂ := ih fun M'' hM'' => hV M'' (List.mem_cons_of_mem _ hM'')
        refine L.gen_congr (L.gen_tensor h₁ h₂) fun y x hy hx => ?_
        obtain rfl := valid_nil hx
        obtain ⟨a, l', rfl, -, -⟩ := valid_cons_split hy
        simp [tensorMap, vacProd]
  -- every term is generated
  have hterm : ∀ τ ∈ terms, GenState M.R M.D M.r (fun a => .inr (remF a)) R.dim Dt.G W
      (fun y => τ.state R.dim (certVac B ((evenAug s lay).mat A)) y) := by
    intro τ hτ
    obtain ⟨hB, hA, hJ, -⟩ := hterms τ hτ
    have hV := hvw τ.word fun M' hM' => by
      simp only [NFTerm.word, List.mem_append, Option.mem_toList] at hM'
      rcases hM' with h | h
      · exact ⟨true, hB M' h⟩
      · exact ⟨false, hA M' h⟩
    exact genState_of_rGenMap (L.gen_comp hV hJ)
  have hsum : GenState M.R M.D M.r (fun a => .inr (remF a)) R.dim Dt.G W
      (fun y => (terms.map fun τ => τ.state R.dim (certVac B ((evenAug s lay).mat A)) y).sum) := by
    rw [RGenMap.genState_iff]
    exact rGenMap_listSum _ terms fun τ hτ => RGenMap.genState_iff.mp (hterm τ hτ)
  exact hsum.ext' fun y hy => (hts y hy).symm

end Coupons

/-! ### The entrance coupons are region maps -/

/-- **The entrance coupons of a certificate are region maps of `PM`**: the junctions on `W_j W_1^∨ W_{p(j)}^∨`, the
vertex coupons on `W_g^∨ Z`, the edge coupon on `W_{R,1} W_{L,1}`. -/
def CouponsPlane (s : Shape) (A : ℕ → FM) (d : CycCode) (PM : SymPlGH.Decision.Even.PlaneMaps (Cert.rolesOf s).dim ℂ) :
    Prop :=
  (∀ sh j, 1 ≤ j → j ≤ (Cert.layOf s).N →
    PM.mem ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).str sh j ++
      (WordNode.dualWord ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s)
        (Cert.cpnRolesOf s)).str sh 1) ++
      WordNode.dualWord ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).str sh
        (predGrade (Cert.layOf s).N j))))
      ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).jn sh j)) ∧
  (∀ sh, ∀ vr ∈ (Cert.cpnRolesOf s).vns sh,
    PM.mem (WordNode.dualWord ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s)
        (Cert.cpnRolesOf s)).str sh vr.2.2.1) ++ (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).decWord sh vr.2.1)
      (vcpOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) d sh vr).B) ∧
  PM.mem ((entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).str true 1 ++
      (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).str false 1)
    (entKitOf s (Cert.layOf s) A (Cert.rolesOf s) (Cert.entRolesOf s) (Cert.cpnRolesOf s)).edge

variable {c : SheetCode} {d : CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- **Without remainders the entrance coupons are region maps**: every state on the empty word is a generated
scalar, and no other word carries an assignment. -/
theorem couponsPlane_zero (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (ha : (evenAug s (Cert.layOf s)).ActionChecks A) (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    CouponsPlane s A d (planeZero hv hlits hex ha hs hok h0) :=
  ⟨fun _ _ _ _ _ _ => genScalar_any _ (Shape.slotModel_trivFlat ha hs hok.nsym) _,
    fun _ _ _ _ _ => genScalar_any _ (Shape.slotModel_trivFlat ha hs hok.nsym) _,
    fun _ _ => genScalar_any _ (Shape.slotModel_trivFlat ha hs hok.nsym) _⟩

/-- **The entrance coupons are region maps at a certificate with remainders** (Section 42, allowed
membership): every coupon is in normal form, so it is the reading of a generated state on its port word. -/
theorem couponsPlane_cert (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (ha : (evenAug s (Cert.layOf s)).ActionChecks A) (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    CouponsPlane s A d (planeOf hv hlits hex ha hD hl hs hok hpos) := by
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hvP := Cert.evenValid_moreP_of_moreG hvG
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP hvP))
  have hPc := Cert.pcLaws_of_moreP hvP hlits hex
  have hlt : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → (Cert.pRolesOf s).rem a < s.nrem :=
    fun a ha' => (hPc.rem a.1 ha' a.2).1
  have hrem : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length →
      (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a).val = (Cert.pRolesOf s).rem a :=
    fun a ha' => certRemF_val (hlt a ha')
  have hdim : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length →
      s.dim ((Cert.pRolesOf s).rem a) = (Cert.rolesOf s).dim a.1 :=
    fun a ha' => (hPc.rem a.1 ha' a.2).2
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  have hOG := Cert.ogLaws_of_moreG hvG hlits hex
  have hnd := (Cert.complLaws_of_moreQ hv hlits hex).curLetters
  have hBk := Cert.bankLaws_of_moreT hvT hlits hex
  have NL := cert_nf_laws (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) hrem hlt hdim hD hl ht hok.nsym hok.kdim
    (Cert.roleLaws_of_moreT hvT hlits hex) hBk.1 (bankOK_of_moreT hvT hex) hOG hnd
  have hC := Cert.cpnLaws_of_moreT hvT hlits hex
  have hokC := cpnOK_of_moreQ hv hex
  -- every coupon is a generated state on its port word
  have hcp : ∀ cp ∈ (Cert.cpnRolesOf s).all, GenState (Shape.slotModel ha).R (Shape.slotModel ha).D
      (Shape.slotModel ha).r (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
      (Shape.slotModel ha).slotDt.G cp.1
      (fun w => (evenAug s (Cert.layOf s)).mat A cp.2.1 (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim cp.1) w) 0) :=
    fun cp hcp => genState_of_isNF _ NL
      (fun sh M' hM => vac_genMap _ hrem hlt hdim hD hl ht hok.nsym hok.kdim hOG hnd sh M' hM)
      (coupon_isNF _ hrem hlt hdim hD hl ht hok.nsym hok.kdim hnd cp (hC.dec cp hcp)
        (fun t ht' => hBk.2 cp hcp t ht') (fun t ht' => hOG.cpn cp hcp t ht') (fun t ht' sh => hC.nat cp hcp t ht' sh))
  refine ⟨fun sh j h1 hj => ?_, fun sh vr hvr => ?_, ?_⟩
  · have hmem : (Cert.cpnRolesOf s).jn sh j ∈ (Cert.cpnRolesOf s).all := by
      simp only [Cert.CpnRoles.all, List.mem_append]
      have := Cert.jn_mem_jns ((Cert.cpnOK_parts hokC).2.1 sh).1 h1 hj
      cases sh
      · exact Or.inl (Or.inl (Or.inl (Or.inl this)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr this)))
    rw [planeOf_mem]
    refine (hcp _ hmem).cast' ?_
    rw [hC.jnWord sh j h1 hj, bentW_eq_dualWord, bentW_eq_dualWord]
    rfl
  · obtain ⟨n, hn, rfl⟩ := vcp_mem hvr
    have hmem : (((Cert.cpnRolesOf s).vns sh).getD n default).1 ∈ (Cert.cpnRolesOf s).all := by
      simp only [Cert.CpnRoles.all, List.mem_append]
      have hm : (((Cert.cpnRolesOf s).vns sh).getD n default).1 ∈ ((Cert.cpnRolesOf s).vns sh).map Prod.fst :=
        List.mem_map_of_mem hvr
      cases sh
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inr hm)
    rw [planeOf_mem]
    refine (hcp _ hmem).cast' ?_
    rw [(hC.vnShape sh n hn).2.2.2.1, bentW_eq_dualWord]
    rfl
  · have hmem : (Cert.cpnRolesOf s).edgeNF ∈ (Cert.cpnRolesOf s).all :=
      List.mem_append_right _ (List.mem_singleton_self _)
    have h := hcp _ hmem
    rw [hC.edge.1, hC.edge.2] at h
    rw [planeOf_mem]
    simp only [entKitOf]
    exact h

end SymPlGH.Decision.Even.Open
