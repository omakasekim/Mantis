# Reporting a security problem

Please do not describe it in a public issue. Use **Report a vulnerability** on the
[security page](https://github.com/omakasekim/Mantis/security) of this repository. Only the maintainer can read what you
write there, and the answer comes in the same place.

The worst bug Mantis can have is a wrong "proved". Worth a report above all:

- a candidate that is accepted although it does not meet the specification, or a specification that means something other than
  its guide says;
- a bundle that `mantis recheck` confirms although its candidate, its axioms or its specification are not what it shows;
- a way for an agent, or for anything it sends, to change or approve the specification of a run;
- a candidate that reaches out of the sandbox it is checked in.

What helps: the specification and the candidate, the output of `mantis doctor`, and what you expected. The fix comes with a
new release, and the changelog says what it was and which bundles should be checked again.

[docs/SECURITY.md](../docs/SECURITY.md) says what Mantis protects, how, and what it does not.
