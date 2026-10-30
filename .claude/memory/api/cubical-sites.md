# Cubical sites API notes

## Bundling a new site: use `GeneratedSite`

`GeneratedSite.lean`: give an `IsCubeFamily P` instance (id + comp closure) and a
`HasSplitFactorization P` instance (every map = split surjection ≫ injection, both in
`P`). The BM generalized Reedy instance on `GeneratedSite P` is then automatic. J and K
are three-line instantiations; the only real work is the split factorization.

- bijective endomorphism ⇒ `IsIso`: `GeneratedSite.isIso_of_bijective` (finite-order
  argument: `orderOf (Equiv.ofBijective _ hf)`, `Equiv.Perm.iterate_eq_pow`,
  `pow_orderOf_eq_one`). Works for any family; no generator knowledge needed.
- Moving a permutation past a face: `permute_comp_face` /
  `IsFaceComposite.permute_comp` (uniform; avoids the 4-case relation (29)).
- J split section: `JFactorization.exists_section`.

## Pitfalls

- `ext x : 2` on a `GeneratedSite`/`CubeHom` equality does **not** introduce `x`
  (`OrderHom.ext` takes no binder pattern there). Write
  `apply hom_ext; apply OrderHom.ext; funext x`.
- Rewriting `F.fac : F.i ≫ F.p = f` for `F : MapFactorizationData _ _ f` fails with
  "motive is not type correct", because `F`'s type mentions `f`. Rewrite with
  `hFG : F.i ≫ F.p = G.i ≫ G.p := F.fac.trans G.fac.symm` instead.
- A `def Equiv.Perm.foo` declared inside `namespace …Cubical` becomes
  `Cubical.Equiv.Perm.foo`, so `π.foo` dot notation fails. Use a plain name (`permRemoveAt`).
- Faithfulness for a functor into a `GeneratedSite`: `map_injective h := hom_ext (by injection h)`.
