module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

namespace Arxiv240213544
universe u v w
open scoped TensorProduct PowerSeries LaurentSeries
structure BialgRep (k : Type*) (A : Type*) (R : Type w) [CommSemiring k] [Semiring A] [Bialgebra k
  A] [CommRing R] [Algebra k R] where
  V : Type w
  [instAddCommGroup : AddCommGroup V]
  [instModuleBase : Module k V]
  [instModule : Module R V]
  [instIsScalarTower : IsScalarTower k R V]
  act : A →ₐ[k] Module.End R V
instance instBialgRepAddCommGroup {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : AddCommGroup M.V :=
  M.instAddCommGroup
instance instBialgRepModuleBase {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : Module k M.V :=
  M.instModuleBase
instance instBialgRepModule {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : Module R M.V := M.instModule
instance instBialgRepScalarTower {k : Type*} {A : Type*} {R : Type w} [CommSemiring k] [Semiring A]
  [Bialgebra k A] [CommRing R] [Algebra k R] (M : BialgRep k A R) : IsScalarTower k R M.V :=
  M.instIsScalarTower
namespace BialgRep
section General
variable {k : Type*} {A : Type*} {R : Type w}
  [CommSemiring k] [Semiring A] [Bialgebra k A] [CommRing R] [Algebra k R]
def unit (k : Type*) (A : Type*) (R : Type w) [CommSemiring k] [Semiring A] [Bialgebra k A]
  [CommRing R] [Algebra k R] : BialgRep k A R where
  V := R
  act := (Algebra.ofId k (Module.End R R)).comp (Bialgebra.counitAlgHom k A)
noncomputable def endTensorAlgHom (U W : Type w) [AddCommGroup U] [Module k U] [Module R U]
  [IsScalarTower k R U] [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W] :
  (Module.End R U ⊗[k] Module.End R W) →ₐ[k] Module.End R (U ⊗[R] W) := Algebra.TensorProduct.lift
  ⟨⟨⟨⟨fun f => f.rTensor W, LinearMap.rTensor_id W U⟩, fun f g => LinearMap.rTensor_comp W f g⟩,
    LinearMap.rTensor_zero W, fun f g => LinearMap.rTensor_add W f g⟩, fun c => TensorProduct.ext'
    fun x y => (TensorProduct.smul_tmul' c x y).symm⟩
  ⟨⟨⟨⟨fun g => g.lTensor U, LinearMap.lTensor_id U W⟩, fun f g => LinearMap.lTensor_comp U f g⟩,
    LinearMap.lTensor_zero U, fun f g => LinearMap.lTensor_add U f g⟩, fun c => TensorProduct.ext'
    fun x y => (congrArg (x ⊗ₜ[R] ·) (algebraMap_smul R c y).symm).trans ((TensorProduct.smul_tmul _
    x y).symm.trans ((TensorProduct.smul_tmul' _ x y).symm.trans (algebraMap_smul R c
    (x ⊗ₜ[R] y))))⟩ (fun _ _ => TensorProduct.ext' fun _ _ => rfl)
noncomputable def tensor (M N : BialgRep k A R) : BialgRep k A R where
  V := M.V ⊗[R] N.V
  act := (endTensorAlgHom (k := k) (R := R) M.V N.V).comp ((Algebra.TensorProduct.map M.act
    N.act).comp (Bialgebra.comulAlgHom k A))
noncomputable def ofList {J : Type*} (F : J → BialgRep k A R) : List J → BialgRep k A R
  | [] => unit k A R
  | j :: js => (F j).tensor (ofList F js)
structure Hom (M N : BialgRep k A R) where
  toLinearMap : M.V →ₗ[R] N.V
  map_act : ∀ (a : A) (x : M.V), toLinearMap (M.act a x) = N.act a (toLinearMap x)
structure Iso (M N : BialgRep k A R) where
  toLinearEquiv : M.V ≃ₗ[R] N.V
  map_act : ∀ (a : A) (x : M.V), toLinearEquiv (M.act a x) = N.act a (toLinearEquiv x)
def IsSubrep (M : BialgRep k A R) (W : Submodule R M.V) : Prop := ∀ (a : A) {x : M.V}, x ∈ W → M.act
  a x ∈ W
def subrep (M : BialgRep k A R) (W : Submodule R M.V) (hW : M.IsSubrep W) : BialgRep k A R where
  V := W
  act := ⟨⟨⟨⟨fun a => LinearMap.restrict (M.act a) (fun _ hx => hW a hx), LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun M.act.map_one x.1)⟩, fun a b => LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (M.act.map_mul a b) x.1)⟩, LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun M.act.map_zero x.1), fun a b => LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (M.act.map_add a b) x.1)⟩, fun c => LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (M.act.commutes c) x.1)⟩
def quotRep (M : BialgRep k A R) (W : Submodule R M.V) (hW : M.IsSubrep W) : BialgRep k A R where
  V := M.V ⧸ W
  act := ⟨⟨⟨⟨fun a => Submodule.mapQ W W (M.act a) (fun _ hx => hW a hx), W.linearMap_qext <|
    LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun M.act.map_one x)⟩, fun a b =>
    W.linearMap_qext <| LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun (M.act.map_mul a
    b) x)⟩, W.linearMap_qext <| LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun
    M.act.map_zero x), fun a b => W.linearMap_qext <| LinearMap.ext fun x => congrArg W.mkQ
    (LinearMap.congr_fun (M.act.map_add a b) x)⟩, fun c => W.linearMap_qext <| LinearMap.ext fun x
    => congrArg W.mkQ (LinearMap.congr_fun (M.act.commutes c) x)⟩
def subquotRep (M : BialgRep k A R) (W₁ W₂ : Submodule R M.V) (h₁ : M.IsSubrep W₁) (h₂ : M.IsSubrep
  W₂) : BialgRep k A R := (M.subrep W₂ h₂).quotRep (W₁.comap W₂.subtype) (fun a x hx => h₁ a (x :=
  x.1) hx)
def IsSimple (M : BialgRep k A R) : Prop := Nontrivial M.V ∧ ∀ W : Submodule R M.V, M.IsSubrep W → W
  = ⊥ ∨ W = ⊤
noncomputable def jhMult (M S : BialgRep k A R) : ℕ := sSup {m : ℕ | ∃ (r : ℕ) (W : Fin (r + 1) →
  Submodule R M.V) (hW : ∀ i, M.IsSubrep (W i)), StrictMono W ∧ Set.ncard {i : Fin r | Nonempty (Iso
  (M.subquotRep (W i.castSucc) (W i.succ) (hW i.castSucc) (hW i.succ)) S)} = m}
end General
section Deformation
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
noncomputable def maxIdealSub (M : BialgRep k A k⟦X⟧) : Submodule k M.V := (LinearMap.range
  (LinearMap.lsmul k⟦X⟧ M.V PowerSeries.X)).restrictScalars k
noncomputable def specializeZero (M : BialgRep k A k⟦X⟧) : BialgRep k A k where
  V := M.V ⧸ M.maxIdealSub
  act := ⟨⟨⟨⟨fun a => Submodule.mapQ M.maxIdealSub M.maxIdealSub ((M.act a).restrictScalars k) (fun
    _ ⟨y, hy⟩ => ⟨M.act a y, (map_smul (M.act a) PowerSeries.X y).symm.trans (congrArg (M.act a)
    hy)⟩), M.maxIdealSub.linearMap_qext <| LinearMap.ext fun x => congrArg M.maxIdealSub.mkQ
    (LinearMap.congr_fun M.act.map_one x)⟩, fun a b => M.maxIdealSub.linearMap_qext <| LinearMap.ext
    fun x => congrArg M.maxIdealSub.mkQ (LinearMap.congr_fun (M.act.map_mul a b) x)⟩,
    M.maxIdealSub.linearMap_qext <| LinearMap.ext fun x => congrArg M.maxIdealSub.mkQ
    (LinearMap.congr_fun M.act.map_zero x), fun a b => M.maxIdealSub.linearMap_qext <| LinearMap.ext
    fun x => congrArg M.maxIdealSub.mkQ (LinearMap.congr_fun (M.act.map_add a b) x)⟩, fun c =>
    M.maxIdealSub.linearMap_qext <| LinearMap.ext fun x => congrArg M.maxIdealSub.mkQ
    (LinearMap.congr_fun (M.act.commutes c) x)⟩
noncomputable def evZero (M : BialgRep k A k⟦X⟧) : M.V →ₗ[k] M.specializeZero.V := Submodule.mkQ
  M.maxIdealSub
noncomputable def toLaurent (M : BialgRep k A k⟦X⟧) : BialgRep k A k⸨X⸩ :=
  let mK : Module k (k⸨X⸩ ⊗[k⟦X⟧] M.V) := Module.compHom _ (HahnSeries.C : k →+* k⸨X⸩)
  let tK : @IsScalarTower k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) HahnSeries.instSMul inferInstance mK.toSMul :=
    @IsScalarTower.mk k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) HahnSeries.instSMul inferInstance mK.toSMul fun c s
    z => (congrArg (· • z) (HahnSeries.C_mul_eq_smul (x := s) (r := c)).symm).trans (mul_smul
    (HahnSeries.C c : k⸨X⸩) s z)
  let tK' : @IsScalarTower k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) (inferInstance : Algebra k k⸨X⸩).toSMul
    inferInstance mK.toSMul := @IsScalarTower.mk k k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) (inferInstance : Algebra
    k k⸨X⸩).toSMul inferInstance mK.toSMul fun c s z => (congrArg (· • z) ((Algebra.smul_def c
    s).trans (congrArg (· * s) (PowerSeries.coe_C (r := c))))).trans (mul_smul (HahnSeries.C c :
    k⸨X⸩) s z)
  let cK : @SMulCommClass k⸨X⸩ k (k⸨X⸩ ⊗[k⟦X⟧] M.V) inferInstance mK.toSMul := @SMulCommClass.mk
    k⸨X⸩ k (k⸨X⸩ ⊗[k⟦X⟧] M.V) inferInstance mK.toSMul fun s c z => (smul_comm s (HahnSeries.C c :
    k⸨X⸩) z : s • (HahnSeries.C c : k⸨X⸩) • z = (HahnSeries.C c : k⸨X⸩) • s • z)
  { V := k⸨X⸩ ⊗[k⟦X⟧] M.V
    instModuleBase := mK
    instIsScalarTower := tK'
    act := @AlgHom.mk k A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ _ _ (@Module.End.instAlgebra k
      k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V) _ _ _ mK _ cK HahnSeries.instSMul tK) (@RingHom.mk A (Module.End k⸨X⸩
      (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ (@MonoidHom.mk A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ (@OneHom.mk
      A (Module.End k⸨X⸩ (k⸨X⸩ ⊗[k⟦X⟧] M.V)) _ _ (fun a => (M.act a).baseChange k⸨X⸩) ((congrArg
      (LinearMap.baseChange k⸨X⸩) M.act.map_one).trans (LinearMap.baseChange_one k⟦X⟧ M.V))) (fun a
      b => (congrArg (LinearMap.baseChange k⸨X⸩) (M.act.map_mul a b)).trans
      (LinearMap.baseChange_mul _ _))) ((congrArg (LinearMap.baseChange k⸨X⸩) M.act.map_zero).trans
      LinearMap.baseChange_zero) (fun a b => (congrArg (LinearMap.baseChange k⸨X⸩) (M.act.map_add a
      b)).trans (LinearMap.baseChange_add _ _))) (fun c => LinearMap.ext fun z =>
      TensorProduct.induction_on z ((map_zero _).trans (map_zero _).symm) (fun s x => (congrArg
      (s ⊗ₜ[k⟦X⟧] ·) ((LinearMap.congr_fun (M.act.commutes c) x).trans (algebraMap_smul k⟦X⟧ c
      x).symm)).trans ((TensorProduct.smul_tmul (algebraMap k k⟦X⟧ c) s x).symm.trans (congrArg
      (· ⊗ₜ[k⟦X⟧] x) ((Algebra.smul_def (algebraMap k k⟦X⟧ c) s).trans (congrArg (· * s)
      (PowerSeries.coe_C (r := c))))))) fun _ _ p q => (map_add _ _ _).trans ((congrArg₂ (· + ·) p
      q).trans (map_add _ _ _).symm)) }
noncomputable def latEmbed (M : BialgRep k A k⟦X⟧) : M.V →ₗ[k⟦X⟧] k⸨X⸩ ⊗[k⟦X⟧] M.V :=
  TensorProduct.mk k⟦X⟧ k⸨X⸩ M.V 1
noncomputable def lattice (M : BialgRep k A k⟦X⟧) : Submodule k⟦X⟧ (k⸨X⸩ ⊗[k⟦X⟧] M.V) :=
  LinearMap.range M.latEmbed
noncomputable def toPSLinearMap {M N : BialgRep k A k⟦X⟧} (f : M.toLaurent.V →ₗ[k⸨X⸩] N.toLaurent.V)
  : (k⸨X⸩ ⊗[k⟦X⟧] M.V) →ₗ[k⟦X⟧] (k⸨X⸩ ⊗[k⟦X⟧] N.V) where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun r z =>
    let w : k⸨X⸩ ⊗[k⟦X⟧] N.V := f z
    (congrArg (f : (k⸨X⸩ ⊗[k⟦X⟧] M.V) → (k⸨X⸩ ⊗[k⟦X⟧] N.V)) (algebraMap_smul k⸨X⸩ r z).symm).trans
      ((f.map_smul (algebraMap k⟦X⟧ k⸨X⸩ r) z).trans (algebraMap_smul k⸨X⸩ r w))
noncomputable def toLaurentTensorEquiv (M N : BialgRep k A k⟦X⟧) : (M.tensor N).toLaurent.V ≃ₗ[k⸨X⸩]
  M.toLaurent.V ⊗[k⸨X⸩] N.toLaurent.V := ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
  k⟦X⟧ k⟦X⟧ k⸨X⸩ k⸨X⸩ k⸨X⸩ M.V k⸨X⸩ N.V).trans (TensorProduct.AlgebraTensorModule.congr
  (TensorProduct.lid k⸨X⸩ k⸨X⸩) (LinearEquiv.refl k⟦X⟧ (M.V ⊗[k⟦X⟧] N.V)))).symm
noncomputable def swapHead (M₁ N₁ M₂ N₂ Q : BialgRep k A k⟦X⟧) (f : (M₁.tensor N₁).toLaurent.V
  ≃ₗ[k⸨X⸩] (M₂.tensor N₂).toLaurent.V) : (M₁.tensor (N₁.tensor Q)).toLaurent.V ≃ₗ[k⸨X⸩] (M₂.tensor
  (N₂.tensor Q)).toLaurent.V := (((toLaurentTensorEquiv M₁ (N₁.tensor Q)).trans (LinearEquiv.lTensor
  M₁.toLaurent.V (toLaurentTensorEquiv N₁ Q))).trans (TensorProduct.assoc k⸨X⸩ M₁.toLaurent.V
  N₁.toLaurent.V Q.toLaurent.V).symm).trans ((((LinearEquiv.rTensor Q.toLaurent.V
  (((toLaurentTensorEquiv M₁ N₁).symm.trans f).trans (toLaurentTensorEquiv M₂ N₂))).trans
  (TensorProduct.assoc k⸨X⸩ M₂.toLaurent.V N₂.toLaurent.V Q.toLaurent.V)).trans (LinearEquiv.lTensor
  M₂.toLaurent.V (toLaurentTensorEquiv N₂ Q).symm)).trans (toLaurentTensorEquiv M₂ (N₂.tensor
  Q)).symm)
noncomputable def swapTail (P N₁ N₂ : BialgRep k A k⟦X⟧) (f : N₁.toLaurent.V ≃ₗ[k⸨X⸩]
  N₂.toLaurent.V) : (P.tensor N₁).toLaurent.V ≃ₗ[k⸨X⸩] (P.tensor N₂).toLaurent.V :=
  ((toLaurentTensorEquiv P N₁).trans (LinearEquiv.lTensor P.toLaurent.V f)).trans
  (toLaurentTensorEquiv P N₂).symm
def YangBaxterEq {J : Set ℤ} (tL : J → BialgRep k A k⟦X⟧)
    (rmat : ∀ i j : J, Iso ((tL i).tensor (tL j)).toLaurent ((tL j).tensor (tL i)).toLaurent) :
    Prop := ∀ i j l : J, (i : ℤ) < (j : ℤ) → (j : ℤ) < (l : ℤ) → ∃ u : k⟦X⟧ˣ,
    (((swapHead (tL i) (tL j) (tL j) (tL i) (tL l) (rmat i j).toLinearEquiv).trans
      (swapTail (tL j) ((tL i).tensor (tL l)) ((tL l).tensor (tL i))
        (rmat i l).toLinearEquiv)).trans
      (swapHead (tL j) (tL l) (tL l) (tL j) (tL i) (rmat j l).toLinearEquiv)).toLinearMap =
    algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) •
    (((swapTail (tL i) ((tL j).tensor (tL l)) ((tL l).tensor (tL j))
      (rmat j l).toLinearEquiv).trans
      (swapHead (tL i) (tL l) (tL l) (tL i) (tL j) (rmat i l).toLinearEquiv)).trans
      (swapTail (tL l) ((tL i).tensor (tL j)) ((tL j).tensor (tL i))
        (rmat i j).toLinearEquiv)).toLinearMap
end Deformation
end BialgRep
structure IsMonoidalSerreSubcat {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] (C :
  BialgRep k A k → Prop) : Prop where
  finite : ∀ M, C M → Module.Finite k M.V
  iso_closed : ∀ {M N}, C M → Nonempty (BialgRep.Iso M N) → C N
  sub_closed : ∀ {M} (W : Submodule k M.V) (hW : M.IsSubrep W), C M → C (M.subrep W hW)
  quot_closed : ∀ {M} (W : Submodule k M.V) (hW : M.IsSubrep W), C M → C (M.quotRep W hW)
  ext_closed : ∀ {M} [Module.Finite k M.V] (W : Submodule k M.V) (hW : M.IsSubrep W), C (M.subrep W
    hW) → C (M.quotRep W hW) → C M
  unit_mem : C (BialgRep.unit k A k)
  tensor_closed : ∀ {M N}, C M → C N → C (M.tensor N)
noncomputable def stdSeq {J : Set ℤ} (d : J →₀ ℕ) : List J := (d.support.sort (fun a b : J => (b :
  ℤ) ≤ (a : ℤ))).flatMap (fun j => List.replicate (d j) j)
noncomputable def costdSeq {J : Set ℤ} (d : J →₀ ℕ) : List J := (stdSeq d).reverse
noncomputable def seqWeight {J : Set ℤ} (ε : List J) : J →₀ ℕ := ε.foldr (fun j acc => acc +
  Finsupp.single j 1) 0
structure PBWTheory {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] (C : BialgRep k A k
  → Prop) (J : Set ℤ) where
  L : J → BialgRep k A k
  ord : PartialOrder (J →₀ ℕ)
  head : (J →₀ ℕ) → BialgRep k A k
  gen_in_C : ∀ j, C (L j) ∧ (L j).IsSimple
  head_in_C : ∀ d, C (head d) ∧ (head d).IsSimple
  std_simple_head : ∀ d, ∃ W : Submodule k (BialgRep.ofList L (stdSeq d)).V, ∃ hW : (BialgRep.ofList
    L (stdSeq d)).IsSubrep W, W ≠ ⊤ ∧ (∀ U : Submodule k (BialgRep.ofList L (stdSeq d)).V,
    (BialgRep.ofList L (stdSeq d)).IsSubrep U → U ≠ ⊤ → U ≤ W) ∧ Nonempty (BialgRep.Iso
    ((BialgRep.ofList L (stdSeq d)).quotRep W hW) (head d))
  head_complete : ∀ S, C S → S.IsSimple → ∃ d, Nonempty (BialgRep.Iso S (head d))
  head_injective : ∀ {d₁ d₂}, Nonempty (BialgRep.Iso (head d₁) (head d₂)) → d₁ = d₂
  jh_diag : ∀ d, (BialgRep.ofList L (stdSeq d)).jhMult (head d) = 1
  jh_lt : ∀ {d d'}, d' ≠ d → (BialgRep.ofList L (stdSeq d)).jhMult (head d') ≠ 0 → ord.lt d' d
noncomputable def zScale {k : Type u} {W : Type u} [Field k] [AddCommGroup W] [Module k⸨X⸩ W]
  [Module k⟦X⟧ W] [IsScalarTower k⟦X⟧ k⸨X⸩ W] (m : ℤ) (S : Submodule k⟦X⟧ W) : Submodule k⟦X⟧ W :=
  S.map ((LinearMap.lsmul k⸨X⸩ W (HahnSeries.single m (1 : k))).restrictScalars k⟦X⟧)
structure ConsistentGCDeformation {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} (P : PBWTheory C J) where
  tL : J → BialgRep k A k⟦X⟧
  finite_tL : ∀ j, Module.Finite k⟦X⟧ (tL j).V
  free_tL : ∀ j, Module.Free k⟦X⟧ (tL j).V
  specialize_iso : ∀ j, Nonempty (BialgRep.Iso (tL j).specializeZero (P.L j))
  rmat : ∀ i j : J, BialgRep.Iso ((tL i).tensor (tL j)).toLaurent ((tL j).tensor (tL i)).toLaurent
  end_scalar : ∀ (i j : J) (f : BialgRep.Hom ((tL i).tensor (tL j)).toLaurent ((tL i).tensor (tL
    j)).toLaurent), ∃ c : k⸨X⸩, f.toLinearMap = c • LinearMap.id
  rmat_maps_lattice : ∀ i j : J, (((tL i).tensor (tL j)).lattice).map (BialgRep.toPSLinearMap (rmat
    i j).toLinearEquiv.toLinearMap) ≤ ((tL j).tensor (tL i)).lattice
  rmat_not_in_max : ∀ i j : J, ¬ (((tL i).tensor (tL j)).lattice).map (BialgRep.toPSLinearMap (rmat
    i j).toLinearEquiv.toLinearMap) ≤ zScale 1 (((tL j).tensor (tL i)).lattice)
  alpha : J → J → ℕ
  rmat_comp : ∀ i j : J, ∃ u : k⟦X⟧ˣ, ((rmat i j).toLinearEquiv.toLinearMap).comp ((rmat j
    i).toLinearEquiv.toLinearMap) = (algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) * HahnSeries.single (alpha i j
    : ℤ) (1 : k)) • LinearMap.id
  yang_baxter : BialgRep.YangBaxterEq tL rmat
namespace ConsistentGCDeformation
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C : BialgRep k A k → Prop} {J
  : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P)
def IsAdmSwap (i j : J) : Prop := D.alpha i j = 0 ∨ (0 < D.alpha i j ∧ (j : ℤ) < (i : ℤ))
noncomputable def adjSwap : ∀ (pre : List J) (i j : J) (post : List J), (BialgRep.ofList D.tL (pre
  ++ i :: j :: post)).toLaurent.V ≃ₗ[k⸨X⸩] (BialgRep.ofList D.tL (pre ++ j :: i ::
  post)).toLaurent.V
  | [], i, j, post => BialgRep.swapHead (D.tL i) (D.tL j) (D.tL j) (D.tL i) (BialgRep.ofList D.tL
    post) (D.rmat i j).toLinearEquiv
  | a :: pre, i, j, post => BialgRep.swapTail (D.tL a) (BialgRep.ofList D.tL (pre ++ i :: j ::
    post)) (BialgRep.ofList D.tL (pre ++ j :: i :: post)) (adjSwap pre i j post)
inductive Intertwines : ∀ (ε₁ ε₂ : List J), ((BialgRep.ofList D.tL ε₁).toLaurent.V ≃ₗ[k⸨X⸩]
  (BialgRep.ofList D.tL ε₂).toLaurent.V) → Prop
  | refl (ε : List J) : Intertwines ε ε (LinearEquiv.refl k⸨X⸩ _)
  | step (pre : List J) (i j : J) (post ε₃ : List J) (f : (BialgRep.ofList D.tL (pre ++ j :: i ::
    post)).toLaurent.V ≃ₗ[k⸨X⸩] (BialgRep.ofList D.tL ε₃).toLaurent.V) : D.IsAdmSwap i j →
    Intertwines (pre ++ j :: i :: post) ε₃ f → Intertwines (pre ++ i :: j :: post) ε₃ ((D.adjSwap
    pre i j post).trans f)
noncomputable def jantzenFil (ε : List J) (n : ℤ) : Submodule k (BialgRep.ofList D.tL
  ε).specializeZero.V := ⨆ (R₁ : {f // D.Intertwines (stdSeq (seqWeight ε)) ε f}) (R₂ : {f //
  D.Intertwines ε (costdSeq (seqWeight ε)) f}), (((⨆ m : ℤ, zScale m (((BialgRep.ofList D.tL (stdSeq
  (seqWeight ε))).lattice).map (BialgRep.toPSLinearMap R₁.1.toLinearMap)) ⊓ zScale (n - m)
  (((BialgRep.ofList D.tL (costdSeq (seqWeight ε))).lattice).comap (BialgRep.toPSLinearMap
  R₂.1.toLinearMap))).comap (BialgRep.ofList D.tL ε).latEmbed).restrictScalars k).map
  (BialgRep.ofList D.tL ε).evZero
noncomputable def grMult (ε : List J) (n : ℤ) (d' : J →₀ ℕ) : ℕ := ⨆ (h₁ : (BialgRep.ofList D.tL
  ε).specializeZero.IsSubrep (D.jantzenFil ε n)) (h₂ : (BialgRep.ofList D.tL
  ε).specializeZero.IsSubrep (D.jantzenFil ε (n + 1))), ((BialgRep.ofList D.tL
  ε).specializeZero.subquotRep (D.jantzenFil ε (n + 1)) (D.jantzenFil ε n) h₂ h₁).jhMult (P.head d')
noncomputable def qClass (ε : List J) : (J →₀ ℕ) →₀ LaurentPolynomial ℤ := ∑ᶠ n : ℤ, ∑ᶠ d' : J →₀ ℕ,
  Finsupp.single d' ((D.grMult ε n d' : LaurentPolynomial ℤ) * LaurentPolynomial.T (2 * n))
end ConsistentGCDeformation
abbrev DeformedKGroup (J : Set ℤ) : Type := (J →₀ ℕ) →₀ LaurentPolynomial ℤ
noncomputable def barInv {J : Set ℤ} : DeformedKGroup J →+ DeformedKGroup J :=
  Finsupp.mapRange.addMonoidHom (LaurentPolynomial.invert (R := ℤ)).toAddMonoidHom
def ConsistentGCDeformation.IsNormal {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C
  : BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) : Prop :=
  ∀ d : J →₀ ℕ, (∀ f, D.Intertwines (stdSeq d) (costdSeq d) f → ((BialgRep.ofList D.tL (stdSeq
  d)).lattice).map (BialgRep.toPSLinearMap f.toLinearMap) ≤ (BialgRep.ofList D.tL (costdSeq
  d)).lattice ∧ ¬ ((BialgRep.ofList D.tL (stdSeq d)).lattice).map (BialgRep.toPSLinearMap
  f.toLinearMap) ≤ zScale 1 ((BialgRep.ofList D.tL (costdSeq d)).lattice)) ∧ D.jantzenFil (stdSeq d)
  0 = ⊤ ∧ ∃ (h₀ : (BialgRep.ofList D.tL (stdSeq d)).specializeZero.IsSubrep (D.jantzenFil (stdSeq d)
  0)) (h₁ : (BialgRep.ofList D.tL (stdSeq d)).specializeZero.IsSubrep (D.jantzenFil (stdSeq d) 1)),
  Nonempty (BialgRep.Iso ((BialgRep.ofList D.tL (stdSeq d)).specializeZero.subquotRep (D.jantzenFil
  (stdSeq d) 1) (D.jantzenFil (stdSeq d) 0) h₁ h₀) (P.head d))
noncomputable def ConsistentGCDeformation.klPoly {k : Type u} {A : Type v} [Field k] [Ring A]
  [Bialgebra k A] {C : BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D :
  ConsistentGCDeformation P) (d d' : J →₀ ℕ) : LaurentPolynomial ℤ := D.qClass (stdSeq d) d'
def IsAssociativeJantzenProduct {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) (twoGamma :
  (J →₀ ℕ) → (J →₀ ℕ) → ℤ) (star : DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J
  →ₗ[LaurentPolynomial ℤ] DeformedKGroup J) : Prop := (∀ d₁ d₂ : J →₀ ℕ, star (D.qClass (stdSeq d₁))
  (D.qClass (stdSeq d₂)) = (LaurentPolynomial.T (twoGamma d₁ d₂) : LaurentPolynomial ℤ) • D.qClass
  (stdSeq d₁ ++ stdSeq d₂)) ∧ (∀ x y w : DeformedKGroup J, star (star x y) w = star x (star y w))
def AssociativityConjecture {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) (twoGamma :
  (J →₀ ℕ) →+ (J →₀ ℕ) →+ ℤ) : Prop := (∀ d₁ d₂ : J →₀ ℕ, twoGamma d₁ d₂ = -twoGamma d₂ d₁) ∧ ∃ star
  : DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup
  J, IsAssociativeJantzenProduct D (fun d₁ d₂ => twoGamma d₁ d₂) star
def pairGammaSum {J : Set ℤ} (twoGamma : (J →₀ ℕ) → (J →₀ ℕ) → ℤ) {n : ℕ} (ds : Fin n → (J →₀ ℕ)) :
  ℤ := ∑ p : Fin n, ∑ q : Fin n, if p < q then twoGamma (ds p) (ds q) else 0
def StrongAssociativityConjecture {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) (twoGamma :
  (J →₀ ℕ) → (J →₀ ℕ) → ℤ) : Prop := ∃ mOp : ∀ n : ℕ, MultilinearMap (LaurentPolynomial ℤ) (fun _ :
  Fin n => DeformedKGroup J) (DeformedKGroup J), (∀ x : Fin 1 → DeformedKGroup J, mOp 1 x = x 0) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ ds : Fin n → (J →₀ ℕ), mOp n (fun p => D.qClass (stdSeq (ds p))) =
  (LaurentPolynomial.T (pairGammaSum twoGamma ds) : LaurentPolynomial ℤ) • D.qClass ((List.finRange
  n).flatMap fun p => stdSeq (ds p))) ∧ (∀ (n r : ℕ) (hrn : r < n), 0 < r → 3 ≤ n → ∀ xs : Fin n →
  DeformedKGroup J, mOp n xs = mOp 2 (Fin.cases (mOp r (fun p => xs ⟨p.1, Nat.lt_trans p.2 hrn⟩))
  (fun _ => mOp (n - r) (fun q => xs ⟨r + q.1, Nat.add_lt_of_lt_sub' q.2⟩))))
def DualityConjecture {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C : BialgRep k A
  k → Prop} {J : Set ℤ} {P : PBWTheory C J} (D : ConsistentGCDeformation P) : Prop := ∀ ε : List J,
  barInv (D.qClass ε) = D.qClass ε.reverse
theorem strong_assoc_implies_assoc {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {C :
  BialgRep k A k → Prop} {J : Set ℤ} {P : PBWTheory C J} {D : ConsistentGCDeformation P} {twoGamma :
  (J →₀ ℕ) → (J →₀ ℕ) → ℤ} (hS : StrongAssociativityConjecture D twoGamma) : ∃ star : DeformedKGroup
  J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J →ₗ[LaurentPolynomial ℤ] DeformedKGroup J,
  IsAssociativeJantzenProduct D twoGamma star := by sorry
section DVRLattices
open PowerSeries
variable {k : Type u} [Field k]
noncomputable def psVal (f : k⟦X⟧) : ℕ := (PowerSeries.order f).toNat
end DVRLattices
abbrev RTTIdx : Type := Fin 2 × Fin 2 × {r : ℕ // 1 ≤ r}
abbrev YangianBialg (k : Type u) [CommSemiring k] : Type u := FreeAlgebra k RTTIdx
section YangianBialgebra
open Finset TensorProduct
open Algebra.TensorProduct (map assoc lid rid)
variable {k : Type u} [CommRing k]
def tMode (k : Type u) [CommRing k] (i j : Fin 2) : ℕ → YangianBialg k
  | 0 => if i = j then 1 else 0
  | r + 1 => FreeAlgebra.ι k (i, j, ⟨r + 1, Nat.succ_pos r⟩)
noncomputable def yangianComulAlgHom (k : Type u) [CommRing k] : YangianBialg k →ₐ[k] (YangianBialg
  k ⊗[k] YangianBialg k) := FreeAlgebra.lift k fun idx =>
  ∑ l : Fin 2, ∑ s ∈ Finset.range (idx.2.2.1 + 1),
    tMode k idx.1 l s ⊗ₜ[k] tMode k l idx.2.1 (idx.2.2.1 - s)
noncomputable def yangianCounitAlgHom (k : Type u) [CommRing k] : YangianBialg k →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => 0
theorem yangianCoalgebra_laws (k : Type u) [CommRing k] : (TensorProduct.assoc k (YangianBialg k)
  (YangianBialg k) (YangianBialg k)).toLinearMap ∘ₗ LinearMap.rTensor (YangianBialg k)
  (yangianComulAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom k).toLinearMap = LinearMap.lTensor
  (YangianBialg k) (yangianComulAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom k).toLinearMap ∧
  LinearMap.rTensor (YangianBialg k) (yangianCounitAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom
  k).toLinearMap = (TensorProduct.mk k k (YangianBialg k)) 1 ∧ LinearMap.lTensor (YangianBialg k)
  (yangianCounitAlgHom k).toLinearMap ∘ₗ (yangianComulAlgHom k).toLinearMap = (TensorProduct.mk k
  (YangianBialg k) k).flip 1 := by sorry
noncomputable instance instYangianCoalgebra (k : Type u) [CommRing k] : Coalgebra k (YangianBialg k)
  where
  comul := (yangianComulAlgHom k).toLinearMap
  counit := (yangianCounitAlgHom k).toLinearMap
  coassoc := (yangianCoalgebra_laws k).1
  rTensor_counit_comp_comul := (yangianCoalgebra_laws k).2.1
  lTensor_counit_comp_comul := (yangianCoalgebra_laws k).2.2
noncomputable instance instYangianBialgebra (k : Type u) [CommRing k] : Bialgebra k (YangianBialg k)
  where
  counit_one := (yangianCounitAlgHom k).map_one
  mul_compr₂_counit := LinearMap.ext₂ (yangianCounitAlgHom k).map_mul
  comul_one := (yangianComulAlgHom k).map_one
  mul_compr₂_comul := LinearMap.ext₂ (yangianComulAlgHom k).map_mul
end YangianBialgebra
section NormalizingSeries
open PowerSeries Finset
def normCoeff : ℕ → ℚ
  | 0 => 1
  | m + 1 => (1 / 2 : ℚ) * ((-1 : ℚ) ^ (m + 1) - (∑ j : Fin m, (Nat.choose m j.1 : ℚ) *
    normCoeff (j.1 + 1)) - ∑ p : Fin m, normCoeff (p.1 + 1) * ∑ j : Fin (m - p.1),
    (Nat.choose (m - p.1 - 1) j.1 : ℚ) * normCoeff (j.1 + 1))
termination_by m => m
decreasing_by
  all_goals first | exact Nat.lt_succ_of_lt (Nat.succ_lt_succ j.2) |
    exact Nat.lt_succ_of_lt (Nat.succ_lt_succ p.2) | omega
def normSeriesQ : ℚ⟦X⟧ := PowerSeries.mk normCoeff
noncomputable def mobiusMinus (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1
def invShiftSeries {R : Type*} [CommRing R] (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n => match n with | 0 => 0 | m + 1 => a ^ m
noncomputable def normShift {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) : R⟦X⟧ :=
  PowerSeries.subst (invShiftSeries a) (PowerSeries.map (algebraMap ℚ R) normSeriesQ)
noncomputable def spinNormSeries {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (a : R) : R⟦X⟧ :=
  ∏ q ∈ Finset.range r, normShift (a + (q : R))
end NormalizingSeries
section SpinRepresentations
open PowerSeries TensorProduct Finset
def spinLaxEnd (R : Type*) [CommRing R] (r : ℕ) (i j : Fin 2) : Module.End R (Fin (r + 1) → R) :=
  if i = 0 ∧ j = 0 then
    ∑ m : Fin (r + 1), ((r - m.1 : ℕ) : R) • (LinearMap.single R (fun _ => R) m ∘ₗ LinearMap.proj m)
  else if i = 1 ∧ j = 1 then
    ∑ m : Fin (r + 1), (m.1 : R) • (LinearMap.single R (fun _ => R) m ∘ₗ LinearMap.proj m)
  else if i = 0 ∧ j = 1 then ∑ m : Fin (r + 1), if 1 ≤ m.1 then (m.1 : R) • (LinearMap.single R
    (fun _ => R) ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ ∘ₗ LinearMap.proj m) else 0
  else ∑ m : Fin (r + 1), if hm : m.1 + 1 < r + 1 then ((r - m.1 : ℕ) : R) •
    (LinearMap.single R (fun _ => R) ⟨m.1 + 1, hm⟩ ∘ₗ LinearMap.proj m) else 0
noncomputable def spinModeEnd (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (a : R) (i j : Fin 2)
  (n : ℕ) : (Fin (r + 1) → R) →ₗ[R] (Fin (r + 1) → R) :=
  (if i = j then PowerSeries.coeff n (spinNormSeries r a) else 0) • LinearMap.id +
    PowerSeries.coeff n (spinNormSeries r a * invShiftSeries (a + ((r - 1 : ℕ) : R))) •
    spinLaxEnd R r i j
noncomputable abbrev ratAlgOf (k R : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R] :
    Algebra
  ℚ R := RingHom.toAlgebra ((algebraMap k R).comp (algebraMap ℚ k))
end SpinRepresentations
section YangianCategory
open PowerSeries Finset TensorProduct Submodule Function BialgRep
open Module (Finite finrank Dual End evalEquiv finrank_zero_iff finrank_tensorProduct)
open LinearMap (ker range mem_ker id_apply mk₂ mk₂_apply ext_ring finrank_range_of_inj
  range_eq_top ker_eq_bot)
open Fin (sum_univ_two isValue val_castSucc val_succ succ_last zero_eta mk_one ext_iff)
open Nat (strong_induction_on cast_ne_zero lt_succ_iff succ_lt_succ not_succ_le_zero cast_one
  cast_sub cast_injective add_sub_add_right le_refl le_succ)
open LinearEquiv (ofBijective)
open Finsupp (single mem_support_iff)
open List (length_cons map_nil prod_nil nil_append cons_append mem_append mem_replicate
  mem_cons_self mem_cons_of_mem map_append pairwise_append)
open Int (ofNat_le)
variable {k : Type u} [Field k]
noncomputable def spinRep (k : Type u) (R : Type u) [Field k] [CharZero k]
    [CommRing R] [Algebra k R] (r : ℕ) (a : R) : BialgRep k (YangianBialg k) R :=
  let _ : Algebra ℚ R := ratAlgOf k R
  { V := Fin (r + 1) → R
    act := FreeAlgebra.lift k fun idx => spinModeEnd R r a idx.1 idx.2.1 idx.2.2.1 }
noncomputable abbrev fundRep (k : Type u) (R : Type u) [Field k] [CharZero k]
    [CommRing R] [Algebra k R] (a : R) : BialgRep k (YangianBialg k) R :=
  spinRep k R 1 a
variable [CharZero k]
abbrev KRList (k : Type u) := List ({r : ℕ // 1 ≤ r} × k)
noncomputable def krRep (k : Type u) [Field k] [CharZero k] :
    KRList k → BialgRep k (YangianBialg k) k :=
  BialgRep.ofList (fun p : {r : ℕ // 1 ≤ r} × k => spinRep k k p.1.1 p.2)
def intervalJ (m : ℕ) : Set ℤ :=
  {j : ℤ | 1 ≤ j ∧ j ≤ (m : ℤ)}
def jOne {m : ℕ} (hm : 1 ≤ m) : intervalJ m :=
  ⟨1, le_rfl, Int.ofNat_le.mpr hm⟩
def jTwo {m : ℕ} (hm : 2 ≤ m) : intervalJ m :=
  ⟨2, Int.ofNat_le.mpr (Nat.le_succ 1), Int.ofNat_le.mpr hm⟩
def jThree : intervalJ 3 :=
  ⟨3, Int.ofNat_le.mpr (Nat.le_add_left 1 2), le_rfl⟩
noncomputable def wt3 (d₁ d₂ d₃ : ℕ) : intervalJ 3 →₀ ℕ :=
  Finsupp.single (jOne (m := 3) (Nat.le_add_left 1 2)) d₁ +
    Finsupp.single (jTwo (m := 3) (Nat.le_succ 2)) d₂ +
    Finsupp.single jThree d₃
def wtDeg {J : Set ℤ} (d : J →₀ ℕ) : ℕ :=
  d.sum fun _ n => n
abbrev degPartialOrder (J : Set ℤ) : PartialOrder (J →₀ ℕ) where
  le := fun d₁ d₂ => d₁ = d₂ ∨ wtDeg d₁ < wtDeg d₂
  lt := fun d₁ d₂ => wtDeg d₁ < wtDeg d₂
  le_refl := fun _ => Or.inl rfl
  le_trans := fun _ _ _ h₁ h₂ =>
    h₁.elim (fun e => e ▸ h₂) fun l₁ =>
      Or.inr (h₂.elim (fun e => e ▸ l₁) (Nat.lt_trans l₁))
  lt_iff_le_not_ge := fun _ _ =>
    ⟨fun h => ⟨Or.inr h, fun hg => hg.elim (fun e => Nat.lt_irrefl _ (e ▸ h))
      (fun l => Nat.lt_asymm h l)⟩,
     fun ⟨hle, hnge⟩ => hle.elim (fun e => absurd (Or.inl e.symm) hnge) id⟩
  le_antisymm := fun _ _ h₁ h₂ =>
    h₁.elim id fun l₁ => h₂.elim Eq.symm fun l₂ => absurd (Nat.lt_trans l₁ l₂) (Nat.lt_irrefl _)
def krOfTriple (k : Type u) [Field k] (d₁ d₂ d₃ : ℕ) : KRList k :=
  let s30 : {r : ℕ // 1 ≤ r} × k := (⟨3, Nat.le_add_left 1 2⟩, 0)
  let s21 : {r : ℕ // 1 ≤ r} × k := (⟨2, Nat.le_succ 1⟩, 1)
  let s20 : {r : ℕ // 1 ≤ r} × k := (⟨2, Nat.le_succ 1⟩, 0)
  let s12 : {r : ℕ // 1 ≤ r} × k := (⟨1, le_rfl⟩, 2)
  let s11 : {r : ℕ // 1 ≤ r} × k := (⟨1, le_rfl⟩, 1)
  let s10 : {r : ℕ // 1 ≤ r} × k := (⟨1, le_rfl⟩, 0)
  if d₂ ≤ min d₁ d₃ then
    List.replicate d₂ s30 ++ List.replicate (d₃ - d₂) s12 ++ List.replicate (d₁ - d₂) s10
  else if d₁ ≤ d₂ ∧ d₂ ≤ d₃ then
    List.replicate d₁ s30 ++ List.replicate (d₂ - d₁) s21 ++ List.replicate (d₃ - d₂) s12
  else if d₃ ≤ d₂ ∧ d₂ ≤ d₁ then
    List.replicate d₃ s30 ++ List.replicate (d₂ - d₃) s20 ++ List.replicate (d₁ - d₂) s10
  else if d₁ ≤ d₃ then
    List.replicate d₁ s30 ++ List.replicate (d₃ - d₁) s21 ++ List.replicate (d₂ - d₃) s11
  else
    List.replicate d₃ s30 ++ List.replicate (d₁ - d₃) s20 ++ List.replicate (d₂ - d₁) s11
noncomputable def headRepJ (k : Type u) [Field k] [CharZero k] {m : ℕ}
    (d : intervalJ m →₀ ℕ) : BialgRep k (YangianBialg k) k :=
  krRep k (krOfTriple k
    (if h1 : 1 ≤ m then d (jOne h1) else 0)
    (if h2 : 2 ≤ m then d (jTwo h2) else 0)
    (if h3 : 3 ≤ m then d ⟨3, Int.ofNat_le.mpr (Nat.le_add_left 1 2), Int.ofNat_le.mpr h3⟩ else 0))
def yangianCat (k : Type u) [Field k] [CharZero k] (m : ℕ)
    (M : BialgRep k (YangianBialg k) k) : Prop :=
  Module.Finite k M.V ∧
  ∀ S : BialgRep k (YangianBialg k) k, S.IsSimple → M.jhMult S ≠ 0 →
    ∃ d : intervalJ m →₀ ℕ, Nonempty (BialgRep.Iso S (headRepJ k d))
noncomputable def yangianGen (k : Type u) [Field k] [CharZero k] {m : ℕ} (j : intervalJ m) :
    BialgRep k (YangianBialg k) k :=
  fundRep k k (((j : ℤ) - 1 : ℤ) : k)
theorem yangianCat_isMonoidalSerreSubcat {m : ℕ} (hm : m ≤ 3) :
    IsMonoidalSerreSubcat (yangianCat k m) := by sorry
theorem yangianPBW_laws (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : m ≤ 3) :
    (∀ j : intervalJ m, yangianCat k m (yangianGen k j) ∧ (yangianGen k j).IsSimple) ∧
    (∀ d : intervalJ m →₀ ℕ, yangianCat k m (headRepJ k d) ∧ (headRepJ k d).IsSimple) ∧
    (∀ d : intervalJ m →₀ ℕ, ∃ (W : Submodule k (ofList (yangianGen k) (stdSeq d)).V)
      (hW : (ofList (yangianGen k) (stdSeq d)).IsSubrep W), W ≠ ⊤ ∧
      (∀ U, (ofList (yangianGen k) (stdSeq d)).IsSubrep U → U ≠ ⊤ → U ≤ W) ∧
      Nonempty (((ofList (yangianGen k) (stdSeq d)).quotRep W hW).Iso (headRepJ k d))) ∧
    (∀ S, yangianCat k m S → S.IsSimple → ∃ d : intervalJ m →₀ ℕ, Nonempty (S.Iso (headRepJ k d))) ∧
    (∀ {d₁ d₂ : intervalJ m →₀ ℕ}, Nonempty ((headRepJ k d₁).Iso (headRepJ k d₂)) → d₁ = d₂) ∧
    (∀ d : intervalJ m →₀ ℕ, (ofList (yangianGen k) (stdSeq d)).jhMult (headRepJ k d) = 1) ∧
    (∀ {d d' : intervalJ m →₀ ℕ}, d' ≠ d →
      (ofList (yangianGen k) (stdSeq d)).jhMult (headRepJ k d') ≠ 0 →
      (degPartialOrder (intervalJ m)).lt d' d) := by sorry
noncomputable def yangianPBW (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : m ≤ 3) :
    PBWTheory (yangianCat k m) (intervalJ m) where
  L := yangianGen k
  ord := degPartialOrder (intervalJ m)
  head := headRepJ k
  gen_in_C := (yangianPBW_laws k m hm).1
  head_in_C := (yangianPBW_laws k m hm).2.1
  std_simple_head := (yangianPBW_laws k m hm).2.2.1
  head_complete := (yangianPBW_laws k m hm).2.2.2.1
  head_injective := (yangianPBW_laws k m hm).2.2.2.2.1
  jh_diag := (yangianPBW_laws k m hm).2.2.2.2.2.1
  jh_lt := (yangianPBW_laws k m hm).2.2.2.2.2.2
end YangianCategory
section YangianDeformations
open BialgRep PowerSeries TensorProduct Finset Submodule Matrix Equiv List Function
  LaurentPolynomial
open TensorProduct (assoc rid)
open LinearMap (proj_apply ker mem_ker baseChange_tmul)
open LinearEquiv (coe_coe)
variable {k : Type u} [Field k]
structure DeformSpec (k : Type u) [Field k] (m : ℕ) where
  shift : intervalJ m → k⟦X⟧
  const_zero : ∀ j : intervalJ m, PowerSeries.constantCoeff (shift j) = 0
  adj_ne : ∀ i j : intervalJ m, (j : ℤ) = (i : ℤ) + 1 → shift j - shift i ≠ 0
noncomputable def DeformSpec.param {m : ℕ} (S : DeformSpec k m) (j : intervalJ m) : k⟦X⟧ :=
  PowerSeries.C (((j : ℤ) - 1 : ℤ) : k) + S.shift j
noncomputable def DeformSpec.alpha {m : ℕ} (S : DeformSpec k m) (i j : intervalJ m) : ℕ :=
  if (j : ℤ) = (i : ℤ) + 1 then psVal (S.shift j - S.shift i)
  else if (i : ℤ) = (j : ℤ) + 1 then psVal (S.shift i - S.shift j) else 0
variable [CharZero k]
theorem deformRmat_laws {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) (i j : intervalJ m) :
    let p := S.param; let V := Fin 2 → k⟦X⟧; let c := (1 - algebraMap k⟦X⟧ k⸨X⸩ (p i - p j) ^ 2)⁻¹
    let r (a b : intervalJ m) : (k⸨X⸩ ⊗[k⟦X⟧] (V ⊗[k⟦X⟧] V)) →ₗ[k⸨X⸩] _ :=
      (LinearMap.id + (p a - p b) • (TensorProduct.comm k⟦X⟧ V V).toLinearMap).baseChange k⸨X⸩
    let M a b := ((fundRep k k⟦X⟧ (p a)).tensor (fundRep k k⟦X⟧ (p b))).toLaurent.act
    LeftInverse (fun z => c • r j i z) (r i j) ∧ RightInverse (fun z => c • r j i z) (r i j) ∧
      ∀ b z, r i j (M i j b z) = M j i b (r i j z) := by sorry
noncomputable def deformRmat {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) (i j : intervalJ m) :
  BialgRep.Iso (((fundRep k k⟦X⟧ (S.param i)).tensor (fundRep k k⟦X⟧ (S.param j))).toLaurent)
  (((fundRep k k⟦X⟧ (S.param j)).tensor (fundRep k k⟦X⟧ (S.param i))).toLaurent) :=
  let p := S.param; let V := Fin 2 → k⟦X⟧; let h := deformRmat_laws hm S i j
  let r a b := (LinearMap.id + (p a - p b) • (TensorProduct.comm k⟦X⟧ V V).toLinearMap).baseChange
    k⸨X⸩
  ⟨{ r i j with
      invFun := fun z => (1 - algebraMap k⟦X⟧ k⸨X⸩ (p i - p j) ^ 2)⁻¹ • r j i z
      left_inv := h.1, right_inv := h.2.1 }, h.2.2⟩
theorem yangianDeform_laws {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) :
    let tL := fun j : intervalJ m => fundRep k k⟦X⟧ (S.param j)
    (∀ j, Nonempty ((tL j).specializeZero.Iso (yangianGen k j))) ∧
    (∀ (i j : intervalJ m)
      (f : BialgRep.Hom ((tL i).tensor (tL j)).toLaurent ((tL i).tensor (tL j)).toLaurent),
      ∃ c : k⸨X⸩, f.toLinearMap = c • .id) ∧
    (∀ i j, (((tL i).tensor (tL j)).lattice).map
      (toPSLinearMap (deformRmat hm S i j).toLinearEquiv.toLinearMap) ≤
      ((tL j).tensor (tL i)).lattice) ∧
    (∀ i j, ¬ (((tL i).tensor (tL j)).lattice).map
      (toPSLinearMap (deformRmat hm S i j).toLinearEquiv.toLinearMap) ≤
      zScale 1 (((tL j).tensor (tL i)).lattice)) ∧
    (∀ i j, ∃ u : k⟦X⟧ˣ, (deformRmat hm S i j).toLinearEquiv.toLinearMap.comp
      (deformRmat hm S j i).toLinearEquiv.toLinearMap =
      (algebraMap k⟦X⟧ k⸨X⸩ (u : k⟦X⟧) * HahnSeries.single (S.alpha i j : ℤ) (1 : k)) •
        LinearMap.id) ∧
    YangBaxterEq tL (deformRmat hm S) := by sorry
noncomputable def yangianDeform {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) :
    ConsistentGCDeformation (yangianPBW k m hm) :=
  { tL := fun j => fundRep k k⟦X⟧ (S.param j)
    finite_tL := fun _ => Module.Finite.pi
    free_tL := fun _ => Module.Free.pi k⟦X⟧ _
    specialize_iso := (yangianDeform_laws hm S).1
    rmat := deformRmat hm S
    end_scalar := (yangianDeform_laws hm S).2.1
    rmat_maps_lattice := (yangianDeform_laws hm S).2.2.1
    rmat_not_in_max := (yangianDeform_laws hm S).2.2.2.1
    alpha := S.alpha
    rmat_comp := (yangianDeform_laws hm S).2.2.2.2.1
    yang_baxter := (yangianDeform_laws hm S).2.2.2.2.2 }
theorem yangianDeform_duality {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) : DualityConjecture
  (yangianDeform hm S) := by sorry
theorem yangianDeform_isNormal {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) : (yangianDeform hm
  S).IsNormal := by sorry
theorem yangianDeform_existsUnique_product {m : ℕ} (hm : m ≤ 3) (S : DeformSpec k m) (twoGamma :
  (intervalJ m →₀ ℕ) → (intervalJ m →₀ ℕ) → ℤ) : let D := yangianDeform hm S
    ∃! star : DeformedKGroup (intervalJ m) →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ m)
      →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ m), ∀ d₁ d₂ : intervalJ m →₀ ℕ, star
      (D.qClass (stdSeq d₁)) (D.qClass (stdSeq d₂)) = (LaurentPolynomial.T (twoGamma d₁ d₂) :
      LaurentPolynomial ℤ) • D.qClass (stdSeq d₁ ++ stdSeq d₂) := by sorry
noncomputable def canonSpec1 (k : Type u) [Field k] : DeformSpec k 1 where
  shift := fun _ => 0
  const_zero := fun _ => map_zero _
  adj_ne := fun i j h _ => not_le.mpr (Int.lt_add_of_le_of_pos i.2.1 Int.one_pos) (h ▸ j.2.2)
theorem rank1_all_conjectures_hold :
    let D := yangianDeform (k := k) (m := 1) (Nat.le_add_right 1 2) (canonSpec1 k)
    D.IsNormal ∧ AssociativityConjecture D 0 ∧ StrongAssociativityConjecture D (fun _ _ => 0) ∧
      DualityConjecture D := by sorry
noncomputable def scaleKGroup {J : Set ℤ} (v : ℕ) : DeformedKGroup J →+ DeformedKGroup J :=
  Finsupp.mapRange.addMonoidHom (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (v :
    ℤ))).toAddMonoidHom
noncomputable def canonSpec2 (k : Type u) [Field k] : DeformSpec k 2 where
  shift := fun j => if (j : ℤ) = 2 then PowerSeries.X else 0
  const_zero := fun j => if h : (j : ℤ) = 2 then (congrArg _ (if_pos h)).trans constantCoeff_X
    else (congrArg _ (if_neg h)).trans (map_zero _)
  adj_ne := fun i j h e => X_ne_zero (R := k) <| (sub_zero X).symm.trans <| (congrArg₂ _
    (if_pos (le_antisymm j.2.2 (h.symm ▸ Int.add_le_add_right i.2.1 1)))
    (if_neg fun c : (i : ℤ) = 2 => not_le.mpr (Int.lt_succ 2)
      (c ▸ (h ▸ j.2.2 : (i : ℤ) + 1 ≤ 2)))).symm.trans e
theorem rank2_deformation_rigidity (S : DeformSpec k 2) (ε : List (intervalJ 2)) :
    let w := S.shift (jTwo le_rfl) - S.shift (jOne (Nat.le_succ 1))
    (yangianDeform (m := 2) (Nat.le_succ 2) S).qClass ε = scaleKGroup (psVal w) ((yangianDeform (m
      := 2) (Nat.le_succ 2) (canonSpec2 k)).qClass ε) := by sorry
end YangianDeformations
section MainCounterexamples
open PowerSeries Matrix Finset Submodule BialgRep Function TensorProduct Fin
open Module (finrank finrank_pos finrank_pi finrank_prod)
open LaurentPolynomial (T T_zero T_add)
open RingHom (map_det mapMatrix_apply)
open Nat (two_pow_pos zero_le pow_lt_pow_right le_succ le_add_left)
section FieldOnly
variable {k : Type u} [Field k]
theorem mkSpec3_laws {a₁ a₂ a₃ : k⟦X⟧} (h₁ : constantCoeff a₁ = 0) (h₂ : constantCoeff a₂ = 0)
 (h₃ : constantCoeff a₃ = 0) (hδ₁ : a₂ - a₁ ≠ 0) (hδ₂ : a₃ - a₂ ≠ 0) :
 (let sh : intervalJ 3 → k⟦X⟧ := fun j =>
   if (j : ℤ) = 1 then a₁ else if (j : ℤ) = 2 then a₂ else a₃
  (∀ j, constantCoeff (sh j) = 0) ∧ ∀ i j : intervalJ 3, (j : ℤ) = i + 1 → sh j - sh i ≠ 0) :=
  by sorry
noncomputable def mkSpec3 (a₁ a₂ a₃ : k⟦X⟧) (h₁ : constantCoeff a₁ = 0) (h₂ : constantCoeff a₂ = 0)
 (h₃ : constantCoeff a₃ = 0) (hδ₁ : a₂ - a₁ ≠ 0) (hδ₂ : a₃ - a₂ ≠ 0) : DeformSpec k 3 :=
 ⟨_, (mkSpec3_laws h₁ h₂ h₃ hδ₁ hδ₂).1, (mkSpec3_laws h₁ h₂ h₃ hδ₁ hδ₂).2⟩
noncomputable def m121MinExp (S : DeformSpec k 3) : ℕ :=
 let δ₁ := S.shift (jTwo (le_succ 2)) - S.shift (jOne (le_add_left 1 2))
 let δ₂ := S.shift jThree - S.shift (jTwo (le_succ 2))
 @ite _ (δ₁ + δ₂ = 0) (Classical.propDecidable _) (psVal δ₁ + psVal δ₂)
  (min (psVal δ₁ + psVal δ₂) (psVal (δ₁ + δ₂)))
end FieldOnly
variable (k : Type u) [Field k] [CharZero k]
variable {k}
noncomputable def resonantSpec3 (k : Type u) [Field k] [CharZero k] : DeformSpec k 3 :=
 mkSpec3 0 X 0 (map_zero _) constantCoeff_X (map_zero _) ((sub_zero (X : k⟦X⟧)).symm ▸ X_ne_zero)
  ((zero_sub (X : k⟦X⟧)).symm ▸ neg_ne_zero.mpr X_ne_zero)
noncomputable def nonuniformSpec3 (k : Type u) [Field k] [CharZero k] : DeformSpec k 3 :=
 mkSpec3 0 X (X + X ^ 2) (map_zero _) constantCoeff_X ((map_add ..).trans ((congrArg₂ (· + ·)
  constantCoeff_X ((map_pow _ _ 2).trans ((congrArg (· ^ 2) constantCoeff_X).trans
   (zero_pow two_ne_zero)))).trans (add_zero 0)))
  ((sub_zero (X : k⟦X⟧)).symm ▸ X_ne_zero)
  ((add_sub_cancel_left (X : k⟦X⟧) _).symm ▸ pow_ne_zero 2 X_ne_zero)
theorem remark327Spec_laws (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : 0 < m)
 (r : Fin (m + 1)) :
 let a₃ : k⟦X⟧ := if r.1 = 0 then 2 * X ^ m else if r.1 = m then 0 else X ^ (m + r.1)
 constantCoeff (X ^ m : k⟦X⟧) = 0 ∧ constantCoeff a₃ = 0 ∧ (X ^ m : k⟦X⟧) - 0 ≠ 0 ∧
  a₃ - X ^ m ≠ 0 := by sorry
noncomputable def remark327Spec (k : Type u) [Field k] [CharZero k] (m : ℕ) (hm : 0 < m)
 (r : Fin (m + 1)) : DeformSpec k 3 :=
 let h := remark327Spec_laws k m hm r; mkSpec3 0 _ _ (map_zero _) h.1 h.2.1 h.2.2.1 h.2.2.2
theorem wallSpec3_laws (k : Type u) [Field k] [CharZero k] {c₁ : k} (hc₁ : c₁ ≠ 0) :
 constantCoeff (C c₁ * X) = 0 ∧ constantCoeff (C (-c₁) * X) = 0 ∧ C c₁ * X - 0 ≠ 0 ∧
  C (-c₁) * X - C c₁ * X ≠ 0 := by sorry
noncomputable def wallSpec3 (k : Type u) [Field k] [CharZero k] (c₁ : k) (hc₁ : c₁ ≠ 0) :
 DeformSpec k 3 :=
 let h := wallSpec3_laws k hc₁; mkSpec3 0 _ _ (map_zero _) h.1 h.2.1 h.2.2.1 h.2.2.2
theorem qClass_m121_universal (S : DeformSpec k 3) :
 let D := yangianDeform (m := 3) le_rfl S
 let j1 := jOne (le_add_left 1 2); let j2 := jTwo (le_succ 2)
 let v₁ := psVal (S.shift j2 - S.shift j1); let v₂ := psVal (S.shift jThree - S.shift j2)
 let em := m121MinExp S
 D.qClass (stdSeq (wt3 1 2 1)) = Finsupp.single (wt3 1 2 1) 1 +
  Finsupp.single (wt3 0 1 1) (T (4 * v₁)) + Finsupp.single (wt3 1 1 0) (T (4 * v₂)) +
  Finsupp.single (wt3 0 0 0) (T (2 * em) + T (2 * (2 * (v₁ + v₂) - em : ℕ))) := by sorry
theorem remark_3_27_negative (m : ℕ) (hm : 0 < m) :
 let D := fun r : Fin (m + 1) => yangianDeform (m := 3) le_rfl (remark327Spec k m hm r)
 (∀ r, (D r).IsNormal ∧ DualityConjecture (D r) ∧
  (D r).alpha (jOne (le_add_left 1 2)) (jTwo (le_succ 2)) = m ∧
  (D r).alpha (jTwo (le_succ 2)) jThree = m ∧
  (D r).alpha (jOne (le_add_left 1 2)) jThree = 0 ∧
  (D r).klPoly (wt3 1 2 1) (wt3 0 0 0) = T (2 * (m + r.1 : ℕ)) + T (2 * (3 * m - r.1 : ℕ))) ∧
 Injective fun r => (D r).klPoly (wt3 1 2 1) (wt3 0 0 0) := by sorry
end MainCounterexamples
section ObstructionAndHigherWall
open PowerSeries Matrix Finset BialgRep Submodule TensorProduct Function Module
variable {k : Type u} [Field k] [CharZero k]
theorem associativity_valuation_obstruction (S : DeformSpec k 3)
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ)
    (star : DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ]
      DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ 3))
    (hassoc : IsAssociativeJantzenProduct (yangianDeform (m := 3) le_rfl S) twoGamma star) :
    let j1 : intervalJ 3 := jOne (Nat.le_add_left 1 2)
    let j2 : intervalJ 3 := jTwo (Nat.le_succ 2)
    let δ₁ := S.shift j2 - S.shift j1
    let δ₂ := S.shift jThree - S.shift j2
    psVal δ₁ = psVal δ₂ ∧ δ₁ + δ₂ ≠ 0 ∧ psVal (δ₁ + δ₂) = psVal δ₁ := by sorry
theorem not_associativity_resonant
    (twoGamma : (intervalJ 3 →₀ ℕ) →+ (intervalJ 3 →₀ ℕ) →+ ℤ) :
    ¬ AssociativityConjecture (yangianDeform (m := 3) le_rfl (resonantSpec3 k)) twoGamma := by sorry
theorem not_strong_associativity_resonant
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ) :
    ¬ StrongAssociativityConjecture (yangianDeform (m := 3) le_rfl (resonantSpec3 k)) twoGamma :=
  by sorry
theorem not_associativity_nonuniform
    (twoGamma : (intervalJ 3 →₀ ℕ) →+ (intervalJ 3 →₀ ℕ) →+ ℤ) :
    ¬ AssociativityConjecture (yangianDeform (m := 3) le_rfl (nonuniformSpec3 k)) twoGamma :=
  by sorry
theorem not_strong_associativity_nonuniform
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ) :
    ¬ StrongAssociativityConjecture
        (yangianDeform (m := 3) le_rfl (nonuniformSpec3 k)) twoGamma := by sorry
end ObstructionAndHigherWall
section HigherResonanceWall
open PowerSeries Matrix Finset BialgRep Submodule TensorProduct Function Module
variable {k : Type u} [Field k] [CharZero k]
theorem qClass_m122_higher_wall {c₁ : k} (hc₁ : c₁ ≠ 0) :
    (yangianDeform (m := 3) le_rfl (wallSpec3 k c₁ hc₁)).qClass (stdSeq (wt3 1 2 2)) =
      Finsupp.single (wt3 1 2 2) 1 +
      Finsupp.single (wt3 1 1 1) (LaurentPolynomial.T 2 + LaurentPolynomial.T 6) +
      Finsupp.single (wt3 0 1 2) (LaurentPolynomial.T 4) +
      Finsupp.single (wt3 0 0 1) (2 * LaurentPolynomial.T 6) +
      Finsupp.single (wt3 1 0 0) (LaurentPolynomial.T 8) := by sorry
theorem not_associativity_higher_wall {c₁ : k} (hc₁ : c₁ ≠ 0)
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ)
    (star : DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ]
      DeformedKGroup (intervalJ 3) →ₗ[LaurentPolynomial ℤ] DeformedKGroup (intervalJ 3)) :
    ¬ IsAssociativeJantzenProduct
        (yangianDeform (m := 3) le_rfl (wallSpec3 k c₁ hc₁)) twoGamma star := by sorry
theorem not_strong_associativity_higher_wall {c₁ : k} (hc₁ : c₁ ≠ 0)
    (twoGamma : (intervalJ 3 →₀ ℕ) → (intervalJ 3 →₀ ℕ) → ℤ) :
    ¬ StrongAssociativityConjecture
        (yangianDeform (m := 3) le_rfl (wallSpec3 k c₁ hc₁)) twoGamma := by sorry
end HigherResonanceWall
end Arxiv240213544

end
